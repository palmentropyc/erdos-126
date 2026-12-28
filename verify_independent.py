#!/usr/bin/env python3
"""
Independent verification script for Erdős Problem #126 extensions.

Written from scratch with distinct algorithms from verify_primary.py:
  - Evaluates Phi_d(a, b) via exact integer Mobius inversion instead of polynomial division.
  - Verifies the exact p-adic valuation classification (Lemma 4.2) directly by integer
    divisibility across split, inert, prime-power, and mixed ramified primes.
  - Uses 50-digit Decimal arithmetic (pivoted LDL^T) to verify CND of log Phi_d and
    log(x^2 + c*x*y + y^2) for c in (-2, 2], and to verify explicit positive witnesses
    at c = 2.25 and c = 3.0.
  - Numerically verifies the Fourier transform identity int cos(xi*t)/(4 cosh^2(t/2)) dt
    = pi*xi / sinh(pi*xi) used in Theorem 5.
  - Explicitly evaluates complex character sums (1/(m-1)) sum_{k=1}^{m-1} omega_k^* Q_p omega_k
    to verify the Step 1 spectral inequality term-by-term.
  - Checks Corollary 3.1 (repunit forms (a^k - b^k)/(a - b)) and Theorem 4 bad-prime
    valuation laws directly, plus positive and negative controls.

Pure Python 3 standard library; does not rely on `assert`.
"""

import cmath
import decimal
import math
import random
import sys
from collections import defaultdict
from decimal import Decimal, getcontext


class IndependentCheckError(RuntimeError):
    pass


def require(cond, msg):
    if not cond:
        raise IndependentCheckError(msg)


# ---------------------------------------------------------------------------
# Independent arithmetic: Mobius function & Mobius inversion for Phi_d(a, b)
# ---------------------------------------------------------------------------

def mobius(n):
    if n == 1:
        return 1
    m = n
    primes = 0
    d = 2
    while d * d <= m:
        if m % d == 0:
            m //= d
            if m % d == 0:
                return 0
            primes += 1
        d = 3 if d == 2 else d + 2
    if m > 1:
        primes += 1
    return -1 if (primes % 2 == 1) else 1


def phi_d_mobius(d, a, b):
    """Exact integer Phi_d(a, b) for distinct positive a, b via Mobius inversion."""
    require(a != b and a > 0 and b > 0, "phi_d_mobius requires distinct positive integers")
    num = 1
    den = 1
    for k in range(1, d + 1):
        if d % k == 0:
            mu = mobius(d // k)
            if mu == 1:
                num *= (a ** k - b ** k)
            elif mu == -1:
                den *= (a ** k - b ** k)
    require(num % den == 0, f"Mobius inversion not exact for d={d}, a={a}, b={b}")
    val = num // den
    require(val > 0, f"Phi_{d}({a},{b}) = {val} <= 0")
    return val


def is_prime_small(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d = 3 if d == 2 else d + 2
    return True


def padic_val(n, p):
    n = abs(n)
    require(n > 0, "padic_val(0)")
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def small_factor_primes(n):
    n = abs(n)
    out = set()
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.add(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.add(n)
    return out


def euler_phi(n):
    res = n
    for p in small_factor_primes(n):
        res = res // p * (p - 1)
    return res


def mult_order(x, p):
    x %= p
    require(x != 0, "mult_order(0)")
    cur = x
    k = 1
    while cur != 1:
        cur = (cur * x) % p
        k += 1
    return k


# ---------------------------------------------------------------------------
# 1. Exhaustive direct check of Lemma 4.2 (p-adic valuation of Phi_d(u, v))
# ---------------------------------------------------------------------------

def verify_lemma2_directly():
    primes = [p for p in range(2, 65) if is_prime_small(p)]
    ds = [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 18, 21]
    checked_pairs = 0
    for d in ds:
        # Check coprime pairs (u, v) with 1 <= v < u <= 14
        for u in range(2, 15):
            for v in range(1, u):
                if math.gcd(u, v) != 1:
                    continue
                val = phi_d_mobius(d, u, v)
                phi_val = euler_phi(d)
                # Strict separation inequality: |u - v|^phi(d) < Phi_d(u, v)
                require((u - v) ** phi_val < val, f"Strict separation failed: d={d}, u={u}, v={v}")
                checked_pairs += 1
                for p in primes:
                    if u % p == 0 or v % p == 0:
                        continue
                    v_actual = padic_val(val, p)
                    if d == 2 and p == 2:
                        require(v_actual == padic_val(u + v, 2), "d=2,p=2 mismatch")
                    elif d % p != 0:
                        if p % d != 1:
                            require(v_actual == 0, f"Inert prime p={p} divided Phi_{d}({u},{v})")
                        else:
                            t = (u * pow(v, -1, p)) % p
                            ord_t = mult_order(t, p)
                            if ord_t == d:
                                require(v_actual >= 1, f"Expected p={p} | Phi_{d}({u},{v})")
                            else:
                                require(v_actual == 0, f"Unexpected p={p} | Phi_{d}({u},{v}) with ord={ord_t}")
                    else:
                        # p | d and d >= 3
                        e = padic_val(d, p)
                        dp = d // (p ** e)
                        if dp == 1:
                            expected = 1 if (u - v) % p == 0 else 0
                            require(v_actual == expected,
                                    f"Prime power d={d}, p={p}, ({u},{v}): got {v_actual}, expected {expected}")
                        else:
                            t = (u * pow(v, -1, p)) % p
                            expected = 1 if (p % dp == 1 and mult_order(t, p) == dp) else 0
                            require(v_actual == expected,
                                    f"Mixed ramified d={d}, p={p}, dp={dp}, ({u},{v}): got {v_actual}, expected {expected}")
    return checked_pairs


# ---------------------------------------------------------------------------
# 2. 50-digit Decimal pivoted LDL^T check of CND & sharp boundary at c = 2
# ---------------------------------------------------------------------------

def dec_ln(x):
    return x.ln()


def dec_exp(x):
    return x.exp()


def dec_cosh(x):
    ex = dec_exp(x)
    return (ex + Decimal(1) / ex) / Decimal(2)


def dec_cos_sin(x):
    # Compute cos(x), sin(x) to 50 digits via range reduction + Taylor series
    pi = Decimal("3.14159265358979323846264338327950288419716939937510582")
    two_pi = Decimal(2) * pi
    k = (x / two_pi).to_integral_value()
    r = x - k * two_pi
    r2 = r * r
    # cos
    c_sum = Decimal(1)
    term = Decimal(1)
    n = 1
    while abs(term) > Decimal("1e-52"):
        term = -term * r2 / Decimal((2 * n - 1) * (2 * n))
        c_sum += term
        n += 1
    # sin
    s_sum = r
    term = r
    n = 1
    while abs(term) > Decimal("1e-52"):
        term = -term * r2 / Decimal((2 * n) * (2 * n + 1))
        s_sum += term
        n += 1
    return c_sum, s_sum


def dec_is_psd(M, tol=Decimal("1e-35")):
    n = len(M)
    A = [[(M[i][j] + M[j][i]) / Decimal(2) for j in range(n)] for i in range(n)]
    min_piv = Decimal("1e100")
    for k in range(n):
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
            max_abs = Decimal(0)
            for i in range(k, n):
                for j in range(k, n):
                    if abs(A[i][j]) > max_abs:
                        max_abs = abs(A[i][j])
            if max_abs > tol * Decimal(1000):
                return False, -max_abs
            return True, min(min_piv, Decimal(0))
        if best_idx != k:
            A[k], A[best_idx] = A[best_idx], A[k]
            for i in range(n):
                A[i][k], A[i][best_idx] = A[i][best_idx], A[i][k]
        piv = A[k][k]
        for i in range(k + 1, n):
            fac = A[i][k] / piv
            for j in range(i, n):
                val = A[i][j] - fac * A[k][j]
                A[i][j] = val
                A[j][i] = val
    return True, min_piv


def dec_is_cnd(L, tol=Decimal("1e-35")):
    n = len(L)
    dn = Decimal(n)
    rm = [sum(L[i]) / dn for i in range(n)]
    tm = sum(rm) / dn
    negP = [[-(L[i][j] - rm[i] - rm[j] + tm) for j in range(n)] for i in range(n)]
    return dec_is_psd(negP, tol=tol)


def verify_decimal_cnd_and_fourier():
    getcontext().prec = 55
    xs = [Decimal("0.3"), Decimal("0.7"), Decimal("1.0"), Decimal("1.9"), Decimal("3.4"), Decimal("7.2")]
    n = len(xs)

    # Positive controls: c in (-2, 2]
    for c_str in ["-1.999", "-1.5", "-1", "0", "1", "1.999", "2"]:
        c = Decimal(c_str)
        L = [[dec_ln(xs[i] * xs[i] + c * xs[i] * xs[j] + xs[j] * xs[j]) for j in range(n)] for i in range(n)]
        ok, piv = dec_is_cnd(L)
        require(ok, f"50-digit CND failed for c={c_str}, piv={piv}")

    # Also verify CND of log Phi_d(x_i, x_j) directly for d=2,3,5,6,7,12 on integers
    ints = [1, 2, 3, 5, 8, 13]
    for d in [2, 3, 5, 6, 7, 12]:
        phi_d = euler_phi(d)
        L = [[Decimal(0)] * len(ints) for _ in range(len(ints))]
        for i in range(len(ints)):
            for j in range(len(ints)):
                if i == j:
                    # Phi_d(a, a) = Phi_d(1) * a^phi(d)
                    fac = small_factor_primes(d)
                    phi1 = list(fac)[0] if len(fac) == 1 else 1
                    val = phi1 * (ints[i] ** phi_d)
                else:
                    val = phi_d_mobius(d, ints[i], ints[j])
                L[i][j] = dec_ln(Decimal(val))
        ok, piv = dec_is_cnd(L)
        require(ok, f"50-digit CND of log Phi_{d} failed, piv={piv}")

    # Negative controls in 50-digit Decimal: c = 2.25 and c = 3.0 MUST FAIL CND!
    pi = Decimal("3.14159265358979323846264338327950288419716939937510582")
    for c_str, alpha_str, R_val, M_half in [("2.25", "0.06", 16, 65), ("3.0", "0.15", 10, 50)]:
        c = Decimal(c_str)
        # beta = acosh(c/2) = ln(c/2 + sqrt((c/2)^2 - 1))
        half_c = c / Decimal(2)
        beta = dec_ln(half_c + (half_c * half_c - Decimal(1)).sqrt())
        xi0 = pi / beta
        alpha = Decimal(alpha_str)
        N = 2 * M_half + 1
        step = Decimal(2 * R_val) / Decimal(2 * M_half)
        s = [Decimal(-R_val) + step * Decimal(k) for k in range(N)]
        z = []
        for t in s:
            cs, sn = dec_cos_sin(xi0 * t)
            zt = dec_exp(-alpha * t * t) * (Decimal(-2) * alpha * t * cs - xi0 * sn)
            z.append(zt)
        require(abs(sum(z)) < Decimal("1e-45"), "50-digit odd vector sum != 0")
        qval = Decimal(0)
        for i in range(N):
            for j in range(N):
                qval += z[i] * z[j] * dec_ln(Decimal(2) * dec_cosh(s[i] - s[j]) + c)
        require(qval > Decimal("1e-20"), f"50-digit negative control failed at c={c_str}: qval={qval}")

    # Verify Fourier identity int_{-inf}^{inf} cos(xi*t) / (4 cosh^2(t/2)) dt = pi*xi / sinh(pi*xi)
    for xi in [0.5, 1.0, 2.5, 4.0]:
        dt = 0.05
        M = 600
        # Even integrand on [-30, 30]
        trap = 0.0
        for k in range(-M, M + 1):
            t = k * dt
            val = math.cos(xi * t) / (4.0 * math.cosh(t / 2.0) ** 2)
            w = 0.5 if abs(k) == M else 1.0
            trap += w * val * dt
        exact = (math.pi * xi) / math.sinh(math.pi * xi)
        require(abs(trap - exact) < 1e-11, f"Fourier identity mismatch at xi={xi}: {trap} vs {exact}")


# ---------------------------------------------------------------------------
# 3. Direct complex character-averaging check (Step 1) + Corollary 3.1 + Thm 4
# ---------------------------------------------------------------------------

def verify_character_averaging_explicit():
    """
    Build the exact K_3 Laplacian Q_p for d=3 on A = {1, 2, 4, 8, 16, 32, 64}
    and directly sum complex character forms (1/2) sum_{k=1}^2 omega_k^* Q_p omega_k
    to verify every algebraic identity in the Step 1 proof of Theorem 1.
    """
    A = [1, 2, 4, 8, 16, 32, 64]
    n = len(A)
    # Collect primes dividing reduced a^2 + ab + b^2
    S = set()
    max_v = defaultdict(int)
    for i in range(n):
        for j in range(i + 1, n):
            g = math.gcd(A[i], A[j])
            val = phi_d_mobius(3, A[i] // g, A[j] // g)
            for p in small_factor_primes(val):
                S.add(p)
                e = padic_val(val, p)
                if e > max_v[p]:
                    max_v[p] = e

    split_primes = sorted(p for p in S if p != 3)
    Qp_list = []
    Rp_list = []
    Cp_list = []
    chi_list = []
    for p in split_primes:
        require(p % 3 == 1, f"Unexpected prime p={p} for d=3")
        K = max_v[p]
        # Find primitive 3rd root mod p^K
        a_try = 2
        while True:
            z0 = pow(a_try, (p - 1) // 3, p)
            if z0 != 1:
                break
            a_try += 1
        zeta = z0
        mod = p
        for _ in range(1, K):
            nxt = mod * p
            val = (pow(zeta, 3, nxt) - 1) % nxt
            inv3 = pow((3 * zeta * zeta) % p, -1, p)
            zeta = (zeta - (val // mod) * inv3 * mod) % nxt
            mod = nxt
        zeta_p = zeta % p
        chi_map = {}
        for a in A:
            u = (a // (p ** padic_val(a, p))) % p
            if u not in chi_map:
                orb = [u, (u * zeta_p) % p, (u * zeta_p * zeta_p) % p]
                t = min(orb)
                chi_map[t] = 0
                chi_map[(t * zeta_p) % p] = 1
                chi_map[(t * zeta_p * zeta_p) % p] = 2
        chi_v = [chi_map[(a // (p ** padic_val(a, p))) % p] for a in A]
        chi_list.append(chi_v)

        Qp = [[0.0] * n for _ in range(n)]
        Rp = [[0.0] * n for _ in range(n)]
        Cp = [[0.0] * n for _ in range(n)]
        w = 0.5 * math.log(p)
        strata = defaultdict(list)
        for idx, a in enumerate(A):
            strata[padic_val(a, p)].append(idx)
        for idxs in strata.values():
            for k in range(1, K + 1):
                pk = p ** k
                fibres = defaultdict(list)
                for idx in idxs:
                    fibres[(A[idx] // (p ** padic_val(A[idx], p))) % pk].append(idx)
                seen = set()
                for x in list(fibres.keys()):
                    if x in seen:
                        continue
                    orb_f = []
                    cur = x
                    for _ in range(3):
                        seen.add(cur)
                        if cur in fibres:
                            orb_f.append((chi_map[cur % p], fibres[cur]))
                        cur = (cur * zeta) % pk
                    if len(orb_f) >= 2:
                        for c1, f1 in orb_f:
                            for i in f1:
                                for j in f1:
                                    Rp[i][j] += 2.0 * w
                                    Qp[i][j] += 2.0 * w
                            for c2, f2 in orb_f:
                                if c1 != c2:
                                    for i in f1:
                                        for j in f2:
                                            Cp[i][j] += w
                                            Qp[i][j] -= w
        Qp_list.append(Qp)
        Rp_list.append(Rp)
        Cp_list.append(Cp)

    Q_tot = [[sum(Qp[i][j] for Qp in Qp_list) for j in range(n)] for i in range(n)]
    T = sum(Q_tot[i][i] for i in range(n))
    Sigma = sum(Cp[i][j] for Cp in Cp_list for i in range(n) for j in range(n))
    zeta3 = cmath.exp(2j * math.pi / 3.0)

    for idx_p, (Qp, Rp, Cp, chi_v) in enumerate(zip(Qp_list, Rp_list, Cp_list, chi_list)):
        lhs_avg = 0.0
        rhs_avg = 0.0
        for k in (1, 2):
            om = [zeta3 ** (k * c) for c in chi_v]
            vp_val = sum(om[i].conjugate() * om[j] * Qp[i][j] for i in range(n) for j in range(n))
            vq_val = sum(om[i].conjugate() * om[j] * Q_tot[i][j] for i in range(n) for j in range(n))
            require(abs(vp_val.imag) < 1e-11 and abs(vq_val.imag) < 1e-11, "Hermitian form not real")
            require(vp_val.real <= vq_val.real + 1e-10, "Q_p <= Q failed on character vector")
            lhs_avg += 0.5 * vp_val.real
            rhs_avg += 0.5 * vq_val.real
        sum_Rp = sum(Rp[i][j] for i in range(n) for j in range(n))
        sum_Cp = sum(Cp[i][j] for i in range(n) for j in range(n))
        require(abs(lhs_avg - (sum_Rp + 0.5 * sum_Cp)) < 1e-10,
                f"Character-averaging exact identity failed: {lhs_avg} vs {sum_Rp + 0.5 * sum_Cp}")
        require(rhs_avg <= 1.5 * T + 1e-10, f"RHS character bound exceeded (3/2)T: {rhs_avg} > {1.5*T}")

    require(Sigma <= len(split_primes) * T + 1e-9, "Exact Sigma <= r*T failed")


def verify_corollary_3_1_and_thm4_bad_primes():
    # Corollary 3.1: repunit forms (a^k - b^k)/(a - b) / gcd(a, b)^(k-1) for k = 2..10
    rng = random.Random(20261228)
    A = sorted(rng.sample(range(1, 18), 10))
    for k in range(2, 11):
        q = min(small_factor_primes(k))
        primes_phiq = set()
        for i in range(len(A)):
            for j in range(i + 1, len(A)):
                g = math.gcd(A[i], A[j])
                u, v = A[i] // g, A[j] // g
                if u < v:
                    u, v = v, u
                rep = (u ** k - v ** k) // (u - v)
                phiq = phi_d_mobius(q, u, v)
                require(rep % phiq == 0, f"Phi_{q} did not divide repunit for k={k}")
                primes_phiq |= small_factor_primes(phiq)
        # Since Phi_q(u,v) | (u^k - v^k)/(u - v), every prime in primes_phiq divides the repunit product
        require(len(A) <= 3 * (q - 1) * (len(primes_phiq) ** 2), f"Corollary 3.1 bound failed for k={k}")

    # Direct integer verification of Theorem 4 bad-prime valuation laws (p | kappa and p | 4k^2 - l^2)
    for kappa, lam in [(2, 1), (4, -3), (6, -5), (11, -6), (12, 7), (15, -14)]:
        # p | kappa law: if vp(a) == vp(b) mod 2*ep then vp(F_red) = 0 if equal else ep
        for p in small_factor_primes(kappa):
            ep = padic_val(kappa, p)
            for m1 in range(4):
                for m2 in range(4):
                    for u1 in (1, 2, 3, 5, 7):
                        if u1 % p == 0:
                            continue
                        for u2 in (1, 2, 3, 5, 7):
                            if u2 % p == 0:
                                continue
                            a = (p ** (2 * ep * m1)) * u1
                            b = (p ** (2 * ep * m2)) * u2
                            g = math.gcd(a, b)
                            val = (kappa * a * a + lam * a * b + kappa * b * b) // (g * g)
                            expected = 0 if m1 == m2 else ep
                            require(padic_val(val, p) == expected,
                                    f"Bad prime p|kappa law failed: ({kappa},{lam}), p={p}")
        # p | 4k^2 - l^2, p not | kappa law: if u1 == u2 mod p^(tp+1), vp(F(u1,u2)) == tp
        for p in small_factor_primes(4 * kappa * kappa - lam * lam):
            if kappa % p == 0:
                continue
            tp = padic_val(2 * kappa + lam, p)
            mod = p ** (tp + 1)
            for u0 in range(1, min(mod, 20)):
                if u0 % p == 0:
                    continue
                for w in range(1, 6):
                    u1 = u0
                    u2 = u0 + w * mod
                    val = kappa * u1 * u1 + lam * u1 * u2 + kappa * u2 * u2
                    require(padic_val(val, p) == tp,
                            f"Ramified prime law failed: ({kappa},{lam}), p={p}, tp={tp}")


def verify_independent_negative_controls():
    # Neg Control A: Omitting one active prime from S breaks sum identity C + B = (1/phi(d)) log Phi_d_red
    A = [1, 3, 7, 9, 21, 63]  # Jun4M witness for E2(3) >= 6, S = {2, 5, 11}
    # If we omit p = 11, sum over {2, 5} cannot match log((a+b)/gcd(a,b)) for pair (1, 21): (1+21)/1 = 22 = 2*11
    val_full = (1 + 21) // math.gcd(1, 21)
    # Remove factors of 2 and 5 only
    rem = val_full
    for p in (2, 5):
        while rem % p == 0:
            rem //= p
    require(rem > 1, "Neg Control A failed: omitting p=11 should leave unfactored remainder")

    # Neg Control B: Step (2*e_p - 1) fails valuation-stratum PSD absorption for e_p=1 (step 1) AND e_p=2 (step 2)
    for ep, step in [(1, 1), (2, 2)]:
        # v = (0, step, 2*step), z = (1, -2, 1): sum T_k^2 = 2*step, (ep/2)*sum S_m^2 = 3*ep
        # Difference = 2*step - 3*ep < 0 whenever step < 1.5*ep!
        v = [0, step, 2 * step]
        z = [1.0, -2.0, 1.0]
        H = [[min(v[i], v[j]) - (0.5 * ep if v[i] == v[j] else 0.0) for j in range(3)] for i in range(3)]
        qval = sum(z[i] * z[j] * H[i][j] for i in range(3) for j in range(3))
        require(qval < -1e-6, f"Neg Control B failed for ep={ep}, step={step}: qval={qval}")


def main():
    print("=== Independent Verification (Erdos Problem #126 Extensions) ===")

    pairs = verify_lemma2_directly()
    print(f"[1] PASS Lemma 4.2 exhaustive p-adic valuation audit ({pairs} coprime pairs across 13 values of d and all p <= 61)")

    verify_decimal_cnd_and_fourier()
    print("[2] PASS 50-digit Decimal CND checks (c in [-1.999, 2], log Phi_d for d=2,3,5,6,7,12)")
    print("    PASS 50-digit Decimal negative controls (c = 2.25 and c = 3.0 fail CND)")
    print("    PASS Fourier transform identity int cos(xi*t)/(4 cosh^2(t/2)) dt = pi*xi/sinh(pi*xi)")

    verify_character_averaging_explicit()
    print("[3] PASS Explicit complex character-averaging identity on K_3 Laplacian (d=3, powers of 2)")

    verify_corollary_3_1_and_thm4_bad_primes()
    print("[4] PASS Corollary 3.1 (repunit forms k=2..10) and Theorem 4 bad-prime valuation laws")

    verify_independent_negative_controls()
    print("[5] PASS Independent negative controls (missing prime caught; sub-2*e_p valuation step rejected)")

    print("\nALL INDEPENDENT CHECKS PASSED.")


if __name__ == "__main__":
    try:
        main()
    except IndependentCheckError as exc:
        print(f"INDEPENDENT VERIFICATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
