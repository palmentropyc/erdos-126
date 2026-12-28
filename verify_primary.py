#!/usr/bin/env python3
"""
Primary verification script for Erdős Problem #126 (reduced, cyclotomic, and
positive-definite symmetric binary quadratic generalizations).

Pure Python 3 standard library only; does not rely on `assert`.
Verifies:
  1. Theorem 1 (Graph-Coloured Laminar Kernel Theorem: exact two-copy matching,
     CND geometry inequality, character-averaging Step 1, and quadratic bounds).
  2. Theorem 2 (Wu's reduced Erdős-Turán function E_2(k) <= 3 k^2).
  3. Theorem 3 (All reduced cyclotomic forms Phi_d(a, b) / gcd(a, b)^phi(d),
     for even d, odd prime d = q via direct K_q Laplacian, and odd composite d).
  4. Theorem 4 (Positive-definite symmetric binary quadratic forms
     kappa*x^2 + lambda*x*y + kappa*y^2 with |lambda| < 2*kappa, gcd(kappa,lambda)=1,
     including valuation-stratum PSD absorption and infinite-order Hensel roots).
  5. Theorem 5 (Exact CND threshold c in (-2, 2] for log(x^2 + c*x*y + y^2),
     including Laplace-Hadamard series and explicit positive witnesses for c > 2).
  6. Positive and negative controls (must accept valid cases and reject invalid ones).
"""

import math
import sys
from collections import defaultdict


class VerificationError(RuntimeError):
    pass


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


# ---------------------------------------------------------------------------
# Basic arithmetic utilities (pure stdlib)
# ---------------------------------------------------------------------------

def factorint(n):
    n = abs(int(n))
    if n <= 1:
        return {}
    res = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            res[d] = c
        d = 3 if d == 2 else d + 2
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def vp(n, p):
    n = abs(int(n))
    if n == 0:
        raise VerificationError("vp(0) requested")
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def up(n, p):
    return n // (p ** vp(n, p))


def totient(n):
    res = n
    for p in factorint(n):
        res = res // p * (p - 1)
    return res


def cyclotomic_coeffs(d):
    """Return coefficients of Phi_d(x) from degree 0 to phi(d) via polynomial division."""
    # Start with x^d - 1 and divide by Phi_k(x) for proper divisors k | d.
    memo = {}
    divs = sorted(k for k in range(1, d + 1) if d % k == 0)
    for k in divs:
        # poly = x^k - 1
        poly = [0] * (k + 1)
        poly[0] = -1
        poly[k] = 1
        for m in divs:
            if m < k and k % m == 0:
                poly = poly_div_exact(poly, memo[m])
        memo[k] = poly
    return memo[d]


def poly_div_exact(num, den):
    """Exact integer polynomial division num / den (lists low-to-high degree)."""
    rem = list(num)
    deg_d = len(den) - 1
    lead_d = den[deg_d]
    deg_n = len(rem) - 1
    q = [0] * (deg_n - deg_d + 1)
    for i in range(deg_n, deg_d - 1, -1):
        c = rem[i]
        if c % lead_d != 0:
            raise VerificationError("Non-exact polynomial division")
        qc = c // lead_d
        q[i - deg_d] = qc
        for j in range(deg_d + 1):
            rem[i - deg_d + j] -= qc * den[j]
    for r in rem:
        if r != 0:
            raise VerificationError("Nonzero remainder in polynomial division")
    return q


def eval_homog_cyclo(d, a, b, coeffs=None):
    if coeffs is None:
        coeffs = cyclotomic_coeffs(d)
    deg = len(coeffs) - 1
    total = 0
    for k, c in enumerate(coeffs):
        if c != 0:
            total += c * (a ** k) * (b ** (deg - k))
    return total


# ---------------------------------------------------------------------------
# Linear algebra utilities (pure Python LDL^T with full pivoting for PSD/CND)
# ---------------------------------------------------------------------------

def is_symmetric_psd(M, tol=1e-9):
    """
    Check if real symmetric matrix M (list of lists) is PSD via pivoted LDL^T.
    Returns (bool_psd, min_pivot).
    """
    n = len(M)
    A = [[0.5 * (M[i][j] + M[j][i]) for j in range(n)] for i in range(n)]
    min_piv = float("inf")
    for k in range(n):
        # Find largest diagonal entry among k..n-1
        best_idx = k
        best_val = A[k][k]
        for i in range(k + 1, n):
            if A[i][i] > best_val:
                best_val = A[i][i]
                best_idx = i
        if best_val < min_piv:
            min_piv = best_val
        if best_val < -tol:
            return False, best_val
        if best_val <= tol:
            # Remaining submatrix must be ~0 if PSD
            max_abs = 0.0
            for i in range(k, n):
                for j in range(k, n):
                    if abs(A[i][j]) > max_abs:
                        max_abs = abs(A[i][j])
            if max_abs > 100.0 * tol:
                return False, -max_abs
            return True, min(min_piv, 0.0)
        if best_idx != k:
            A[k], A[best_idx] = A[best_idx], A[k]
            for i in range(n):
                A[i][k], A[i][best_idx] = A[i][best_idx], A[i][k]
        piv = A[k][k]
        for i in range(k + 1, n):
            factor = A[i][k] / piv
            for j in range(i, n):
                val = A[i][j] - factor * A[k][j]
                A[i][j] = val
                A[j][i] = val
    return True, min_piv


def is_symmetric_cnd(C, tol=1e-9):
    """Check if symmetric matrix C is CND by checking -P C P is PSD."""
    n = len(C)
    row_mean = [sum(C[i]) / n for i in range(n)]
    total_mean = sum(row_mean) / n
    neg_centered = [
        [-(C[i][j] - row_mean[i] - row_mean[j] + total_mean) for j in range(n)]
        for i in range(n)
    ]
    return is_symmetric_psd(neg_centered, tol=tol)


# ---------------------------------------------------------------------------
# Laminarity & Two-Copy Hall Matching (explicit augmenting-path matching)
# ---------------------------------------------------------------------------

def check_laminar_family(fam, n):
    uniq = list(set(fam))
    for u in uniq:
        if len(u) < 2:
            return False, f"support size {len(u)} < 2"
        for idx in u:
            if idx < 0 or idx >= n:
                return False, f"vertex {idx} out of range"
    for i in range(len(uniq)):
        ui = uniq[i]
        for j in range(i + 1, len(uniq)):
            uj = uniq[j]
            if not (ui.isdisjoint(uj) or ui.issubset(uj) or uj.issubset(ui)):
                return False, f"crossing supports {sorted(ui)} and {sorted(uj)}"
    return True, "ok"


def find_two_copy_matching(fam, n):
    """
    Construct an injection H: V -> V x {0, 1}, H(i) = (h(i), eps_i),
    with h(i) in A_i \\ {i}, where A_i is a smallest support in fam containing i
    (or V if none). Uses standard DFS augmenting paths.
    """
    all_v = frozenset(range(n))
    uniq = list(set(fam))
    adj = []
    for i in range(n):
        cands = [u for u in uniq if i in u]
        Ai = min(cands, key=len) if cands else all_v
        nbrs = []
        for j in sorted(Ai):
            if j != i:
                nbrs.append(2 * j)
                nbrs.append(2 * j + 1)
        adj.append(nbrs)

    match_r = [-1] * (2 * n)

    def dfs(u, visited):
        for v in adj[u]:
            if visited[v]:
                continue
            visited[v] = True
            if match_r[v] == -1 or dfs(match_r[v], visited):
                match_r[v] = u
                return True
        return False

    for i in range(n):
        visited = [False] * (2 * n)
        if not dfs(i, visited):
            raise VerificationError(f"Two-copy Hall matching failed at vertex {i}")

    h = [-1] * n
    usage = [0] * n
    for slot, u in enumerate(match_r):
        if u != -1:
            target = slot // 2
            h[u] = target
            usage[target] += 1
    for i in range(n):
        check(h[i] != -1 and h[i] != i, "Invalid two-copy matching assignment")
        check(usage[i] <= 2, f"Vertex {i} used {usage[i]} > 2 times")
    return h


def verify_abstract_theorem_budgets(n, C, R, Q, families_per_prime, m_list, bipartite_all, direct_kq=None):
    """
    Verify both Step 1 (spectral/character budget) and Step 2 (two-copy matching
    and CND geometry budget) directly on concrete kernels.
    """
    r = len(families_per_prime)
    check(n >= 2 and r >= 1, "Need n >= 2 and r >= 1")
    ok_cnd, piv_cnd = is_symmetric_cnd(C, tol=1e-8)
    check(ok_cnd, f"C failed CND (min piv of -PCP = {piv_cnd})")
    ok_psd, piv_psd = is_symmetric_psd(Q, tol=1e-8)
    check(ok_psd, f"Q failed PSD (min piv = {piv_psd})")

    for i in range(n):
        check(abs(C[i][i]) < 1e-11, f"C[{i}][{i}] != 0")
        for j in range(n):
            if i != j:
                check(R[i][j] < C[i][j] - 1e-12, f"Strict separation failed at ({i},{j}): R={R[i][j]} >= C={C[i][j]}")

    Sigma = sum(C[i][j] for i in range(n) for j in range(n))
    T = sum(Q[i][i] for i in range(n))
    check(Sigma > 0 and T > 0, "Sigma and T must be positive")

    # CND geometry weights h_i = 2*n*S_i - Sigma >= 0
    row_sums = [sum(C[i]) for i in range(n)]
    h_vec = [2.0 * n * row_sums[i] - Sigma for i in range(n)]
    for i in range(n):
        check(h_vec[i] >= -1e-7, f"CND geometry h_{i} = {h_vec[i]} < 0")
        for j in range(n):
            check(n * n * C[i][j] <= h_vec[i] + h_vec[j] + 1e-7,
                  f"CND geometry pair bound failed at ({i},{j})")

    # Verify Step 2 via explicit two-copy matchings
    K_max = max(len(flist) for flist in families_per_prime)
    T_check = 0.0
    for p_idx, flist in enumerate(families_per_prime):
        for fam, M_mat in flist:
            ok_lam, msg = check_laminar_family(fam, n)
            check(ok_lam, f"Non-laminar family at prime index {p_idx}: {msg}")
            h_map = find_two_copy_matching(fam, n)
            # Check M(i, i) == M(i, h(i)) and M(i, h(i)) <= C(i, h(i)) (or scaled for direct_kq)
            diag_sum = 0.0
            for i in range(n):
                j = h_map[i]
                check(abs(M_mat[i][i] - M_mat[i][j]) < 1e-10,
                      f"Minimality failed: M({i},{i})={M_mat[i][i]} != M({i},{j})={M_mat[i][j]}")
                if direct_kq is None:
                    check(M_mat[i][j] <= C[i][j] + 1e-10,
                          f"M({i},{j})={M_mat[i][j]} > C({i},{j})={C[i][j]}")
                    diag_sum += M_mat[i][i]
                else:
                    q = direct_kq
                    check((q - 1) * M_mat[i][j] <= (q - 1) * C[i][j] + 1e-10,
                          "K_q domination failed")
                    diag_sum += (q - 1) * M_mat[i][i]
            if direct_kq is None:
                check(n * diag_sum <= 3.0 * Sigma + 1e-7, "Step 2 single-family bound failed")
            else:
                check(n * diag_sum <= 3.0 * (direct_kq - 1) * Sigma + 1e-7, "Step 2 K_q bound failed")
            T_check += diag_sum

    check(abs(T_check - T) < 1e-8, f"Trace mismatch: T_check={T_check} vs T={T}")

    # Verify Step 1 budget
    if direct_kq is not None:
        check(Sigma <= r * T + 1e-7, f"Step 1 K_q failed: Sigma={Sigma} > r*T={r*T}")
        check(n <= 3 * (direct_kq - 1) * r * r + 1e-9, "Final K_q bound failed")
    elif bipartite_all or len(set(m_list)) == 1:
        check(Sigma <= r * T + 1e-7, f"Step 1 bipartite/uniform failed: Sigma={Sigma} > r*T={r*T}")
        check(n <= 3 * K_max * r * r + 1e-9, "Final bipartite/uniform bound failed")
    else:
        m_min = min(m_list)
        factor = m_min / (m_min - 1.0)
        check(Sigma <= factor * r * T + 1e-7, f"Step 1 general failed: Sigma={Sigma} > {factor}*r*T")
        check(n <= 3.0 * K_max * factor * r * r + 1e-9, "Final general bound failed")
    return Sigma, T


# ---------------------------------------------------------------------------
# Cyclotomic and Hensel helpers
# ---------------------------------------------------------------------------

def prim_root_order_d_mod_pk(p, K, d):
    d_primes = list(factorint(d).keys())
    a = 2
    while True:
        z0 = pow(a, (p - 1) // d, p)
        if z0 != 1 and all(pow(z0, d // q, p) != 1 for q in d_primes):
            break
        a += 1
    r = z0
    cur_mod = p
    for _ in range(1, K):
        nxt = cur_mod * p
        val = (pow(r, d, nxt) - 1) % nxt
        deriv = (d * pow(r, d - 1, p)) % p
        inv_d = pow(deriv, -1, p)
        k = (-(val // cur_mod) * inv_d) % p
        r = (r + k * cur_mod) % nxt
        cur_mod = nxt
    check(pow(r, d, p ** K) == 1, "Hensel lift of d-th root failed")
    return r


def build_chi_sparse(vals_mod_p, alpha_p, m, p):
    chi = {}
    for u in vals_mod_p:
        if u not in chi:
            orb = []
            x = u
            for _ in range(m):
                orb.append(x)
                x = (x * alpha_p) % p
            t = min(orb)
            x = t
            for c in range(m):
                chi[x] = c
                x = (x * alpha_p) % p
    return chi


def edge_colouring_Gd(m):
    units = [s for s in range(1, m) if math.gcd(s, m) == 1]
    if m % 2 == 0:
        return [[(x, (x + s) % m) for x in range(0, m, 2)] for s in units]
    matchings = []
    for s in units:
        if s < m - s:
            cyc = [(k * s) % m for k in range(m)]
            M0 = [(cyc[k], cyc[k + 1]) for k in range(0, m - 1, 2)]
            M1 = [(cyc[k], cyc[k + 1]) for k in range(1, m - 1, 2)]
            M2 = [(cyc[m - 1], cyc[0])]
            matchings.extend([M0, M1, M2])
    return matchings


def hensels_root_quad(kappa, lam, p, K):
    # Find one root of kappa*t^2 + lam*t + kappa = 0 mod p^K, p odd, p not | kappa*(4*kappa^2 - lam^2)
    disc = (lam * lam - 4 * kappa * kappa) % p
    # Tonelli-Shanks for sqrt(disc) mod p
    if pow(disc, (p - 1) // 2, p) != 1:
        return None
    # Simple Tonelli-Shanks
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    if s == 1:
        sq = pow(disc, (p + 1) // 4, p)
    else:
        z = 2
        while pow(z, (p - 1) // 2, p) != p - 1:
            z += 1
        c = pow(z, q, p)
        x = pow(disc, (q + 1) // 2, p)
        t = pow(disc, q, p)
        m = s
        while t != 1:
            i = 1
            tt = (t * t) % p
            while tt != 1:
                tt = (tt * tt) % p
                i += 1
            b = pow(c, 1 << (m - i - 1), p)
            x = (x * b) % p
            t = (t * b * b) % p
            c = (b * b) % p
            m = i
        sq = x
    check((sq * sq - disc) % p == 0, "Tonelli-Shanks failed")
    inv2k = pow((2 * kappa) % p, -1, p)
    r = ((-lam + sq) * inv2k) % p
    cur_mod = p
    for _ in range(1, K):
        nxt = cur_mod * p
        f_r = (kappa * r * r + lam * r + kappa) % nxt
        fp_r = (2 * kappa * r + lam) % p
        inv_fp = pow(fp_r, -1, p)
        k = (-(f_r // cur_mod) * inv_fp) % p
        r = (r + k * cur_mod) % nxt
        cur_mod = nxt
    check((kappa * r * r + lam * r + kappa) % (p ** K) == 0, "Quadratic Hensel lift failed")
    return r


def mult_order_mod_p(a, p):
    # Compute multiplicative order of a mod p
    fac = factorint(p - 1)
    ord_val = p - 1
    for q in fac:
        while ord_val % q == 0 and pow(a, ord_val // q, p) == 1:
            ord_val //= q
    return ord_val


# ---------------------------------------------------------------------------
# Test Runners for Theorems 2, 3, 4, 5
# ---------------------------------------------------------------------------

def verify_cyclotomic_instance(d, A, use_direct_kq=False):
    n = len(A)
    phi_d = totient(d)
    coeffs = cyclotomic_coeffs(d)
    S_red = set()
    max_v = defaultdict(int)
    for i in range(n):
        for j in range(i + 1, n):
            g = math.gcd(A[i], A[j])
            val = eval_homog_cyclo(d, A[i] // g, A[j] // g, coeffs)
            check(val > 1, f"Reduced Phi_{d}({A[i]},{A[j]}) = {val} <= 1")
            for p, e in factorint(val).items():
                S_red.add(p)
                if e > max_v[p]:
                    max_v[p] = e

    C = [[0.0] * n for _ in range(n)]
    R = [[0.0] * n for _ in range(n)]
    B = [[0.0] * n for _ in range(n)]
    Q = [[0.0] * n for _ in range(n)]
    families_per_prime = []
    m_list = []
    bipartite_all = True

    for p in sorted(S_red):
        strata = defaultdict(list)
        for idx, a in enumerate(A):
            strata[vp(a, p)].append(idx)

        if d == 2 and p == 2:
            for idxs in strata.values():
                for i in idxs:
                    for j in idxs:
                        B[i][j] += math.log(2)
            K = max_v[2]
            fam = []
            M_mat = [[0.0] * n for _ in range(n)]
            w = math.log(2)
            for v0, idxs in strata.items():
                for k in range(2, K + 1):
                    mod = 2 ** k
                    fibres = defaultdict(list)
                    for idx in idxs:
                        fibres[up(A[idx], 2) % mod].append(idx)
                    seen = set()
                    for x, f0 in fibres.items():
                        if x in seen:
                            continue
                        nx = (-x) % mod
                        seen.add(x)
                        seen.add(nx)
                        f1 = fibres.get(nx, [])
                        if f0 and f1:
                            U = frozenset(f0 + f1)
                            fam.append(U)
                            for i in U:
                                for j in U:
                                    M_mat[i][j] += w
                            for i in f0:
                                for j in f0:
                                    R[i][j] += w; Q[i][j] += w
                            for i in f1:
                                for j in f1:
                                    R[i][j] += w; Q[i][j] += w
                            for i in f0:
                                for j in f1:
                                    C[i][j] += w; C[j][i] += w
                                    Q[i][j] -= w; Q[j][i] -= w
            families_per_prime.append([(fam, M_mat)])
            m_list.append(2)

        elif d % p != 0:
            check(p % d == 1, f"Prime p={p} divides Phi_{d}(u,v) but p != 1 mod {d}")
            K = max_v[p]
            zeta = prim_root_order_d_mod_pk(p, K, d)
            zeta_p = zeta % p
            vals_p = set(up(a, p) % p for a in A)
            chi = build_chi_sparse(vals_p, zeta_p, d, p)
            w = math.log(p) / phi_d

            if use_direct_kq:
                # Single laminar family of mixed q-orbits (d = q odd prime)
                fam = []
                M_mat = [[0.0] * n for _ in range(n)]
                for v0, idxs in strata.items():
                    for k in range(1, K + 1):
                        mod = p ** k
                        fibres = defaultdict(list)
                        for idx in idxs:
                            fibres[up(A[idx], p) % mod].append(idx)
                        visited_res = set()
                        for x in list(fibres.keys()):
                            if x in visited_res:
                                continue
                            # Collect full d-orbit mod p^k
                            orb_fibres = []
                            cur = x
                            for _ in range(d):
                                visited_res.add(cur)
                                if cur in fibres:
                                    orb_fibres.append((chi[cur % p], fibres[cur]))
                                cur = (cur * zeta) % mod
                            if len(orb_fibres) >= 2:
                                U = frozenset(idx for _, fl in orb_fibres for idx in fl)
                                fam.append(U)
                                for i in U:
                                    for j in U:
                                        M_mat[i][j] += w
                                for c1, fl1 in orb_fibres:
                                    for i in fl1:
                                        for j in fl1:
                                            R[i][j] += (d - 1) * w
                                            Q[i][j] += (d - 1) * w
                                    for c2, fl2 in orb_fibres:
                                        if c1 != c2:
                                            for i in fl1:
                                                for j in fl2:
                                                    C[i][j] += w
                                                    Q[i][j] -= w
                families_per_prime.append([(fam, M_mat)])
                m_list.append(d)
                bipartite_all = False
            else:
                if d % 2 == 1:
                    bipartite_all = False
                matchings = edge_colouring_Gd(d)
                p_fams = []
                for M_edge in matchings:
                    fam = []
                    M_mat = [[0.0] * n for _ in range(n)]
                    edge_map = {c1: (c2 - c1) % d for c1, c2 in M_edge}
                    for v0, idxs in strata.items():
                        for k in range(1, K + 1):
                            mod = p ** k
                            fibres = defaultdict(list)
                            for idx in idxs:
                                fibres[up(A[idx], p) % mod].append(idx)
                            for x, f0 in fibres.items():
                                cx = chi[x % p]
                                if cx not in edge_map:
                                    continue
                                s = edge_map[cx]
                                y = (x * pow(zeta, s, mod)) % mod
                                f1 = fibres.get(y, [])
                                if f0 and f1:
                                    U = frozenset(f0 + f1)
                                    fam.append(U)
                                    for i in U:
                                        for j in U:
                                            M_mat[i][j] += w
                                    for i in f0:
                                        for j in f0:
                                            R[i][j] += w; Q[i][j] += w
                                    for i in f1:
                                        for j in f1:
                                            R[i][j] += w; Q[i][j] += w
                                    for i in f0:
                                        for j in f1:
                                            C[i][j] += w; C[j][i] += w
                                            Q[i][j] -= w; Q[j][i] -= w
                    p_fams.append((fam, M_mat))
                families_per_prime.append(p_fams)
                m_list.append(d)
        else:
            # p | d and d >= 3
            e = vp(d, p)
            dp = d // (p ** e)
            w = math.log(p) / phi_d
            if dp == 1:
                # Pure PSD baseline
                for v0, idxs in strata.items():
                    fibres = defaultdict(list)
                    for idx in idxs:
                        fibres[up(A[idx], p) % p].append(idx)
                    for f0 in fibres.values():
                        for i in f0:
                            for j in f0:
                                B[i][j] += w
            else:
                check(p % dp == 1, f"Ramified prime p={p} for d={d}, d'={dp} has p != 1 mod d'")
                if dp % 2 == 1:
                    bipartite_all = False
                zeta_p = prim_root_order_d_mod_pk(p, 1, dp)
                vals_p = set(up(a, p) % p for a in A)
                chi = build_chi_sparse(vals_p, zeta_p, dp, p)
                matchings = edge_colouring_Gd(dp)
                p_fams = []
                for M_edge in matchings:
                    fam = []
                    M_mat = [[0.0] * n for _ in range(n)]
                    edge_map = {c1: (c2 - c1) % dp for c1, c2 in M_edge}
                    for v0, idxs in strata.items():
                        fibres = defaultdict(list)
                        for idx in idxs:
                            fibres[up(A[idx], p) % p].append(idx)
                        for x, f0 in fibres.items():
                            cx = chi[x]
                            if cx not in edge_map:
                                continue
                            s = edge_map[cx]
                            y = (x * pow(zeta_p, s, p)) % p
                            f1 = fibres.get(y, [])
                            if f0 and f1:
                                U = frozenset(f0 + f1)
                                fam.append(U)
                                for i in U:
                                    for j in U:
                                        M_mat[i][j] += w
                                for i in f0:
                                    for j in f0:
                                        R[i][j] += w; Q[i][j] += w
                                for i in f1:
                                    for j in f1:
                                        R[i][j] += w; Q[i][j] += w
                                for i in f0:
                                    for j in f1:
                                        C[i][j] += w; C[j][i] += w
                                        Q[i][j] -= w; Q[j][i] -= w
                    p_fams.append((fam, M_mat))
                families_per_prime.append(p_fams)
                m_list.append(dp)

    # Check B is PSD
    ok_b, piv_b = is_symmetric_psd(B, tol=1e-9)
    check(ok_b, f"Baseline B not PSD for d={d} (min piv = {piv_b})")

    # Check exact sum identity and difference inequality
    max_err = 0.0
    min_gap = float("inf")
    for i in range(n):
        for j in range(n):
            g = math.gcd(A[i], A[j])
            val = eval_homog_cyclo(d, A[i] // g, A[j] // g, coeffs)
            target = math.log(val) / phi_d
            if i == j:
                check(abs(C[i][i]) < 1e-12, f"Diagonal C[{i}][{i}] != 0")
                check(B[i][i] <= target + 1e-10, f"Diagonal B[{i}][{i}] > target for d={d}")
            else:
                err = abs((C[i][j] + B[i][j]) - target)
                if err > max_err:
                    max_err = err
                check(err < 1e-9, f"Sum identity error {err} at ({i},{j}) for d={d}")
                diff_bound = math.log(abs(A[i] - A[j]) // g)
                check(R[i][j] + B[i][j] <= diff_bound + 1e-9,
                      f"Difference inequality failed at ({i},{j}) for d={d}")
                gap = C[i][j] - R[i][j]
                if gap < min_gap:
                    min_gap = gap
                check(gap > 1e-12, f"Strict separation failed at ({i},{j}) for d={d}")

    direct_kq = d if use_direct_kq else None
    verify_abstract_theorem_budgets(n, C, R, Q, families_per_prime, m_list, bipartite_all, direct_kq=direct_kq)

    # Check explicit Theorem 2 / Theorem 3 bound
    r_tot = len(S_red)
    if d % 2 == 0:
        check(n <= 3 * phi_d * r_tot * r_tot, f"Even cyclotomic bound failed for d={d}")
    elif len(factorint(d)) == 1 and list(factorint(d).values())[0] == 1:
        check(n <= 3 * (d - 1) * r_tot * r_tot, f"Odd prime cyclotomic bound failed for d={d}")
    else:
        check(4 * n <= 27 * phi_d * r_tot * r_tot, f"Odd composite cyclotomic bound failed for d={d}")
    return r_tot, max_err, min_gap


def verify_quadratic_form_instance(kappa, lam, A):
    check(kappa >= 1 and abs(lam) < 2 * kappa and math.gcd(kappa, abs(lam)) == 1,
          "Invalid quadratic form parameters")
    bad_kappa = factorint(kappa)
    bad_disc = {p: e for p, e in factorint(4 * kappa * kappa - lam * lam).items() if p not in bad_kappa}

    M_kappa = 1
    for p, ep in bad_kappa.items():
        M_kappa *= 2 * ep
    N_kl = 1
    for p in bad_disc:
        tp = vp(2 * kappa + lam, p)
        N_kl *= (p - 1) * (p ** tp)

    buckets = defaultdict(list)
    for a in A:
        key = []
        for p, ep in sorted(bad_kappa.items()):
            key.append(vp(a, p) % (2 * ep))
        for p in sorted(bad_disc.keys()):
            tp = vp(2 * kappa + lam, p)
            key.append(up(a, p) % (p ** (tp + 1)))
        buckets[tuple(key)].append(a)
    A_prime = max(buckets.values(), key=len)
    n = len(A_prime)
    check(n * M_kappa * N_kl >= len(A), "Pigeonhole count violation")
    if n < 2:
        return 0, 0, 0.0, False

    S_red = set()
    max_v = defaultdict(int)
    for i in range(n):
        for j in range(i + 1, n):
            g = math.gcd(A_prime[i], A_prime[j])
            u, v = A_prime[i] // g, A_prime[j] // g
            val = kappa * u * u + lam * u * v + kappa * v * v
            check(val >= 3, f"Reduced F({u},{v}) = {val} < 3")
            for p, e in factorint(val).items():
                S_red.add(p)
                if e > max_v[p]:
                    max_v[p] = e

    S_good = sorted(p for p in S_red if p not in bad_kappa and p not in bad_disc)
    check(len(S_good) >= 1, "S_good empty for |A'| >= 2")

    # Verify valuation-stratum PSD absorption lemma directly for every p | kappa
    for p, ep in bad_kappa.items():
        # Matrix H_ij = min(vp(ai), vp(aj)) - (ep/2) * 1_{vp(ai) == vp(aj)} must be PSD on sum(z)=0
        H = [
            [(min(vp(A_prime[i], p), vp(A_prime[j], p))
              - (0.5 * ep if vp(A_prime[i], p) == vp(A_prime[j], p) else 0.0)) * math.log(p)
             for j in range(n)]
            for i in range(n)
        ]
        # Center H: P H P must be PSD
        rm = [sum(H[i]) / n for i in range(n)]
        tm = sum(rm) / n
        PHP = [[H[i][j] - rm[i] - rm[j] + tm for j in range(n)] for i in range(n)]
        ok_abs, piv_abs = is_symmetric_psd(PHP, tol=1e-9)
        check(ok_abs, f"Valuation-stratum absorption failed for p={p}, e_p={ep}, piv={piv_abs}")

    C = [[0.0] * n for _ in range(n)]
    R = [[0.0] * n for _ in range(n)]
    Q = [[0.0] * n for _ in range(n)]
    families_per_prime = []
    m_list = []
    bipartite_all = True
    saw_infinite_order = False

    for p in S_good:
        check(p >= 3, f"Even prime p=2 appeared in S_good for ({kappa},{lam})")
        K = max_v[p]
        alpha = hensels_root_quad(kappa, lam, p, K)
        check(alpha is not None, f"No Hensel root for good prime p={p}")
        alpha_p = alpha % p
        m_p = mult_order_mod_p(alpha_p, p)
        check(m_p >= 3, f"m_p={m_p} < 3 for good prime p={p}")
        if K >= 2 and pow(alpha, m_p, p * p) != 1:
            saw_infinite_order = True
        if m_p % 2 == 1:
            bipartite_all = False
        vals_p = set(up(a, p) % p for a in A_prime)
        chi = build_chi_sparse(vals_p, alpha_p, m_p, p)
        matchings = [set(), set(), set()]
        if m_p % 2 == 0:
            for c in range(0, m_p, 2):
                matchings[0].add(c)
            for c in range(1, m_p, 2):
                matchings[1].add(c)
        else:
            for c in range(0, m_p - 1, 2):
                matchings[0].add(c)
            for c in range(1, m_p - 1, 2):
                matchings[1].add(c)
            matchings[2].add(m_p - 1)

        strata = defaultdict(list)
        for idx, a in enumerate(A_prime):
            strata[vp(a, p)].append(idx)
        w = 0.5 * math.log(p)
        p_fams = []
        for M_set in matchings:
            if not M_set:
                continue
            fam = []
            M_mat = [[0.0] * n for _ in range(n)]
            for v0, idxs in strata.items():
                for k in range(1, K + 1):
                    mod = p ** k
                    fibres = defaultdict(list)
                    for idx in idxs:
                        fibres[up(A_prime[idx], p) % mod].append(idx)
                    for x, f0 in fibres.items():
                        if chi[x % p] not in M_set:
                            continue
                        ax = (alpha * x) % mod
                        f1 = fibres.get(ax, [])
                        if f0 and f1:
                            U = frozenset(f0 + f1)
                            fam.append(U)
                            for i in U:
                                for j in U:
                                    M_mat[i][j] += w
                            for i in f0:
                                for j in f0:
                                    R[i][j] += w; Q[i][j] += w
                            for i in f1:
                                for j in f1:
                                    R[i][j] += w; Q[i][j] += w
                            for i in f0:
                                for j in f1:
                                    C[i][j] += w; C[j][i] += w
                                    Q[i][j] -= w; Q[j][i] -= w
            p_fams.append((fam, M_mat))
        families_per_prime.append(p_fams)
        m_list.append(m_p)

    # Check exact identity for C (including diagonal!) and strict separation
    max_err = 0.0
    for i in range(n):
        for j in range(n):
            g = math.gcd(A_prime[i], A_prime[j])
            u, v = A_prime[i] // g, A_prime[j] // g
            val = kappa * u * u + lam * u * v + kappa * v * v
            target = 0.5 * math.log(val)
            for p, ep in bad_kappa.items():
                if vp(A_prime[i], p) != vp(A_prime[j], p):
                    target -= 0.5 * ep * math.log(p)
            for p in bad_disc:
                if vp(A_prime[i], p) == vp(A_prime[j], p):
                    target -= 0.5 * vp(2 * kappa + lam, p) * math.log(p)
            err = abs(C[i][j] - target)
            if err > max_err:
                max_err = err
            check(err < 1e-9, f"Exact C identity error {err} at ({i},{j}) for ({kappa},{lam})")

    verify_abstract_theorem_budgets(n, C, R, Q, families_per_prime, m_list, bipartite_all)
    check(2 * n <= 27 * len(S_good) * len(S_good), "Theorem 4 |A'| bound failed")
    return n, len(S_good), max_err, saw_infinite_order


def verify_cnd_threshold():
    # Positive controls: c in (-2, 2] must be CND, and Laplace-Hadamard series must match
    xs = [0.2, 0.5, 1.0, 1.7, 2.3, 4.1, 9.5, 25.0]
    n = len(xs)
    for c in [-1.95, -1.5, -1.0, 0.0, 1.0, 1.5, 1.99, 2.0]:
        L = [[math.log(xs[i] ** 2 + c * xs[i] * xs[j] + xs[j] ** 2) for j in range(n)] for i in range(n)]
        ok, piv = is_symmetric_cnd(L, tol=1e-9)
        check(ok, f"Positive control failed: L_c not CND for c={c}, piv={piv}")
        # Check Laplace-Hadamard series expansion matches log(x^2 + c*x*y + y^2)
        for i in range(n):
            for j in range(n):
                H_ij = (xs[i] * xs[j]) / ((xs[i] + xs[j]) ** 2)
                u = (2.0 - c) * H_ij
                check(0.0 <= u < 1.0, f"Series radius violation u={u} for c={c}")
                # Sum up to 4000 terms (since u <= 0.9875 at c=-1.95, 0.9875^4000 < 1e-21)
                series = 2.0 * math.log(xs[i] + xs[j])
                upow = u
                for m in range(1, 4000):
                    series -= upow / m
                    upow *= u
                    if upow < 1e-16:
                        break
                check(abs(series - L[i][j]) < 1e-11, f"Series mismatch at c={c}")

    # Negative controls: c > 2 MUST FAIL CND (explicit analytical odd test vector psi_alpha!)
    for c in [2.5, 3.0, 4.0, 5.0]:
        beta = math.acosh(c / 2.0)
        xi0 = math.pi / beta
        alpha = 0.15
        R_rad = 12.0
        M_half = 100
        N = 2 * M_half + 1
        s = [-R_rad + (2.0 * R_rad * k) / (2 * M_half) for k in range(N)]
        # psi_alpha(t) = d/dt (exp(-alpha*t^2) * cos(xi0*t)), odd => exact sum 0
        z = [math.exp(-alpha * t * t) * (-2.0 * alpha * t * math.cos(xi0 * t) - xi0 * math.sin(xi0 * t)) for t in s]
        check(abs(sum(z)) < 1e-12, "Odd test vector did not sum to 0")
        qval = 0.0
        for i in range(N):
            for j in range(N):
                qval += z[i] * z[j] * math.log(2.0 * math.cosh(s[i] - s[j]) + c)
        check(qval > 1e-10, f"Negative control FAILED: expected z^T L_c z > 0 for c={c}, got {qval}")
        # Also verify is_symmetric_cnd rejects L_c on this grid
        G = [[math.log(2.0 * math.cosh(s[i] - s[j]) + c) for j in range(N)] for i in range(N)]
        ok, piv = is_symmetric_cnd(G, tol=1e-12)
        check(not ok, f"Negative control FAILED: is_symmetric_cnd falsely accepted c={c}")


def verify_negative_controls():
    # Negative Control 1: Valuation-stratum absorption FAILS without step 2*e_p!
    # Take e_p = 1, valuations (0, 1, 2) (step 1 instead of 2), z = (1, -2, 1):
    # z^T (min(vi, vj) - 0.5*1_{vi==vj}) z = 2 - 3 = -1 < 0!
    v_bad = [0, 1, 2]
    z_bad = [1.0, -2.0, 1.0]
    H_bad = [[min(v_bad[i], v_bad[j]) - (0.5 if v_bad[i] == v_bad[j] else 0.0) for j in range(3)] for i in range(3)]
    q_bad = sum(z_bad[i] * z_bad[j] * H_bad[i][j] for i in range(3) for j in range(3))
    check(q_bad < -0.5, f"Neg Control 1 failed: expected negative value, got {q_bad}")
    rm = [sum(H_bad[i]) / 3.0 for i in range(3)]
    tm = sum(rm) / 3.0
    PHP_bad = [[H_bad[i][j] - rm[i] - rm[j] + tm for j in range(3)] for i in range(3)]
    ok_bad, _ = is_symmetric_psd(PHP_bad, tol=1e-9)
    check(not ok_bad, "Neg Control 1 failed: PSD checker accepted step-1 valuation matrix")

    # Negative Control 2: Ramified p=2 anomaly for 11*x^2 - 6*x*y + 11*y^2 without u_2 mod 2^(t_2+1) pigeonholing
    # u=1, v=5, w=9 have v_2(F(1,9))=4, v_2(F(1,5))=8, v_2(F(5,9))=8 -> non-constant valuation without congruence!
    v19 = vp(11 * 1 * 1 - 6 * 1 * 9 + 11 * 9 * 9, 2)
    v15 = vp(11 * 1 * 1 - 6 * 1 * 5 + 11 * 5 * 5, 2)
    check(v19 == 4 and v15 == 8, f"Neg Control 2 failed: got v19={v19}, v15={v15}")

    # Negative Control 3: Crossing (non-laminar) family MUST be rejected by check_laminar_family
    non_lam = [frozenset([0, 1]), frozenset([1, 2])]
    ok_lam, _ = check_laminar_family(non_lam, 3)
    check(not ok_lam, "Neg Control 3 failed: crossing family accepted as laminar")


def main():
    print("=== Primary Verification (Erdos Problem #126 Extensions) ===")

    # 1. Theorem 2: Wu's E_2(k) witnesses (Wu 2019, Lee/Jun4M, plus structured sets)
    wu_sets = {
        "Wu_k2_powers_of_2": [1, 2, 4, 8],
        "Jun4M_k3_divisors_63": [1, 3, 7, 9, 21, 63],
        "Jun4M_k3_alt": [35, 49, 77, 175, 275, 385],
        "Jun4M_k4_a": [2, 23, 46, 138, 322, 598, 782],
        "Jun4M_k4_b": [1, 7, 14, 31, 49, 119, 161],
        "Interval_20": list(range(1, 21)),
        "Mixed_powers_24": [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 21, 24, 25, 27, 28, 32, 36, 49, 64],
    }
    print("\n[1] Theorem 2 (Wu's reduced E_2(k) <= 3 k^2):")
    for name, A in wu_sets.items():
        r, err, gap = verify_cyclotomic_instance(2, A)
        print(f"  PASS {name:22s}: n={len(A):2d}, r={r:2d}, 3r^2={3*r*r:4d}, id_err={err:.1e}, min(C-R)={gap:.4f}")

    # 2. Theorem 3: Cyclotomic forms Phi_d(a,b) / gcd(a,b)^phi(d)
    print("\n[2] Theorem 3 (Cyclotomic forms Phi_d, even / odd prime K_q / odd composite):")
    A_cyclo_med = [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 18, 21, 25, 27, 32]
    A_cyclo_sm = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14]
    for d in [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 18, 21]:
        A_use = A_cyclo_sm if d in (15, 18, 21) else A_cyclo_med
        is_odd_prime = (d >= 3 and len(factorint(d)) == 1 and list(factorint(d).values())[0] == 1)
        r, err, gap = verify_cyclotomic_instance(d, A_use, use_direct_kq=is_odd_prime)
        mode = "direct-Kq" if is_odd_prime else ("bipartite" if d % 2 == 0 else "3-match")
        print(f"  PASS d={d:2d} (phi={totient(d):2d}, {mode:9s}): n={len(A_use):2d}, r={r:3d}, id_err={err:.1e}, min(C-R)={gap:.4f}")
    # Also test Furedi-Gyarmati (2026) Table 1 extremal sets for d=3 (a^2 + ab + b^2)
    for name, A_fg in [
        ("FG26_powers2_n7", [1, 2, 4, 8, 16, 32, 64]),
        ("FG26_smooth_n8", [2, 3, 4, 6, 9, 12, 18, 36]),
    ]:
        r, err, gap = verify_cyclotomic_instance(3, A_fg, use_direct_kq=True)
        print(f"  PASS {name:16s} (d=3): n={len(A_fg):2d}, r={r:2d}, 6r^2={6*r*r:4d}, id_err={err:.1e}, min(C-R)={gap:.4f}")

    # 3. Theorem 4: Positive-definite symmetric binary quadratic forms
    print("\n[3] Theorem 4 (Symmetric positive-definite quadratic forms kappa*x^2 + lambda*xy + kappa*y^2):")
    # Construct rich A with multiples and powers so A' has >= 4 elements and infinite-order roots appear
    A_quad = sorted(set(list(range(1, 140)) + [2**k for k in range(1, 9)] + [3**k for k in range(1, 6)]))
    inf_order_count = 0
    for kappa, lam in [(1, 1), (1, -1), (1, 0), (2, 1), (2, -1), (3, 2), (3, -2),
                       (4, 1), (4, -3), (5, 1), (5, -1), (6, -5), (7, -4), (11, -6), (11, 6)]:
        n_p, r_g, err, inf_ord = verify_quadratic_form_instance(kappa, lam, A_quad)
        if inf_ord:
            inf_order_count += 1
        print(f"  PASS ({kappa:2d},{lam:+2d}): |A'|={n_p:2d}, r_good={r_g:3d}, id_err={err:.1e}, inf_order_root={inf_ord}")
    check(inf_order_count >= 3, f"Expected >= 3 forms exhibiting infinite-order Hensel roots, saw {inf_order_count}")

    # 4. Theorem 5: Sharp CND boundary c in (-2, 2]
    print("\n[4] Theorem 5 (Exact CND threshold c in (-2, 2]):")
    verify_cnd_threshold()
    print("  PASS positive controls c in [-1.95, 2.0] (CND + Laplace-Hadamard series)")
    print("  PASS negative controls c in [2.5, 5.0] (explicit odd test vectors give z^T L_c z > 0)")

    # 5. Additional negative controls
    print("\n[5] Additional negative controls:")
    verify_negative_controls()
    print("  PASS Neg Control 1 (valuation-stratum absorption fails at step 1, requires step 2*e_p)")
    print("  PASS Neg Control 2 (11x^2 - 6xy + 11y^2 has anomalous v_2 jump without u_2 congruence)")
    print("  PASS Neg Control 3 (crossing family properly rejected as non-laminar)")

    print("\nALL PRIMARY CHECKS PASSED.")


if __name__ == "__main__":
    try:
        main()
    except VerificationError as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
