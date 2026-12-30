# Square-Root Prime-Support Bounds for Reduced, Cyclotomic, and Positive-Definite Symmetric Binary Quadratic Generalizations of Erdős Problem #126

## 1. Statement, Background, and Summary of Results

**Status of the printed problem.** Erdős Problem #126 asks whether $f(n)/\log n \to \infty$, where $f(n)$ is the largest integer such that every $n$-element set $A \subseteq \mathbb{N}$ satisfies
$$
\omega\!\left(\prod_{a \neq b \in A} (a + b)\right) \ge f(n),
$$
with $\omega(m)$ denoting the number of distinct prime divisors of $m$. **This printed question has already been answered in the affirmative by others.** In September 2026, a pre-release version of GPT-6 Astra (in the FrontierMath Erdős benchmark, documented in Tom Adamczewski's Lean 4 repository `https://github.com/tadamcz/erdos126` and Adamczewski–Bloom, arXiv:2609.25050, and expounded in Bao, `https://doi.org/10.5281/zenodo.24461439`, November 2026) and an independent Lean 4 development (`https://github.com/JohnVictor36/Erdos_126_lean`) proved the quantitative lower bound $f(n) \gg \sqrt{n}$, specifically $|A| \le 3|S(A)|^2$ for every finite $A \subset \mathbb{Z}_{>0}$ with $|A| \ge 2$ (and $|A| \le 3|S(A)|^2 + 2$ for finite $A \subseteq \mathbb{N}$), where $S(A)$ is the set of primes dividing $a + b$ for some distinct $a, b \in A$. Meanwhile, the true asymptotic order of $f(n)$, including Erdős's side question $f(n) = o(n/\log n)$ (which remains open in Formal Conjectures `ErdosProblems/126.lean`), is still open; the interval construction $A = \{1, \dots, n\}$ gives $f(n) \le \pi(2n - 1) \sim 2n/\log n$.

**Related open questions in the Problem #126 literature.** Two natural extensions of the Erdős–Turán theorem (1934) had remained at logarithmic lower bounds (equivalently exponential cardinality upper bounds):
1. **Wu's reduced pairwise-sum function $E_2(k)$** (B.-L. Wu, *Sumsets with restricted number of prime factors*, Lith. Math. J. 59 (2019), 251–260; also investigated computationally in `https://github.com/Jun4M/erdos126` / `https://doi.org/10.5281/zenodo.21991689`): define
   $$
   E_2(k) := \max\!\left\{ |A| : A \subset \mathbb{Z}_{>0} \text{ finite},\ \omega\!\left(\prod_{a \neq b \in A} \frac{a + b}{\gcd(a, b)}\right) \le k \right\}.
   $$
   Dividing out $\gcd(a, b)$ removes primes shared by $a$ and $b$ (for instance, divisor sets collapse $\binom{\tau(N)}{2}$ pair conditions to coprime divisor pairs). Wu proved $E_1(k) \le E_2(k) \le 2^k$, and the exponential upper bound $2^k$ was the best known bound for $E_2(k)$.
2. **Higher-degree symmetric binary forms** (E. Füredi and K. Gyarmati, *Erdős–Turán Theorem and Eulerian Integers*, arXiv:2602.07545, February 2026): using norms in the ring of Eulerian integers $\mathbb{Z}[\omega]$, Füredi and Gyarmati proved logarithmic lower bounds (Corollaries 1 and 2 of arXiv:2602.07545):
   $$
   \omega\!\left(\prod_{a \neq b \in A} (a^2 - ab + b^2)\right) > \frac{\log |A| - \log 38}{2 \log 3}, \qquad
   \omega\!\left(\prod_{a \neq b \in A} (a^2 + ab + b^2)\right) > \frac{\log |A| - \log 146}{2 \log 3},
   $$
   and via Győry–Sárközy–Stewart obtained $\gg \log |A|$ for certain higher-degree polynomials (Theorem 3 of arXiv:2602.07545).

**Our results (all proved by hand for all $n \ge 2$, independently checked computationally).** We introduce a multi-coloured graph-Laplacian generalization of the signed laminar-kernel method (Theorem 1), an elementary Laplace–Hadamard criterion for conditional negative definiteness (Theorem 5), valuation-stratified $p$-adic orbit decompositions, and a valuation-stratum PSD absorption lemma. Together, these establish square-root lower bounds for:
- Wu's reduced Erdős–Turán function $E_2(k)$ (Theorem 2, sharpening $E_2(k) \le 2^k$ to $E_2(k) \le 3k^2$);
- every reduced homogeneous cyclotomic binary form $\Phi_d(a, b)/\gcd(a, b)^{\varphi(d)}$ for all $d \ge 2$ (Theorem 3, upgrading Füredi–Gyarmati's $\log |A|$ bounds for $a^2 \pm ab + b^2$ to $\sqrt{|A|/6}$ even in reduced form, and yielding $\gg_k \sqrt{|A|}$ for all reduced repunit forms $(a^k - b^k)/(a - b)$, Corollary 3.1);
- every reduced positive-definite symmetric primitive binary quadratic form $\kappa x^2 + \lambda xy + \kappa y^2$ with $\kappa \ge 1$, $|\lambda| < 2\kappa$, $\gcd(\kappa, \lambda) = 1$ (Theorem 4, handling non-monic forms and infinite-order $p$-adic Hensel roots);
- the exact analytic boundary of the logarithmic quadratic kernel $L_c(x, y) = \log(x^2 + cxy + y^2)$ on $(0, \infty)$: $L_c$ is conditionally negative semidefinite if and only if $c \in (-2, 2]$ (Theorem 5).

---

## 2. Preliminaries and the Graph-Coloured Laminar Kernel Theorem

For a finite set $V$ of size $n \ge 2$ and a real symmetric kernel $H : V \times V \to \mathbb{R}$, we write $q_H(z) := \sum_{i, j \in V} z_i z_j H(i, j)$ for $z \in \mathbb{R}^V$, and for complex vectors $w \in \mathbb{C}^V$ we write $w^* H w := \sum_{i, j \in V} \overline{w_i} w_j H(i, j)$. Note that if $H$ is real symmetric and positive semidefinite (PSD, i.e., $q_H(z) \ge 0$ for all $z \in \mathbb{R}^V$), then $w^* H w = q_H(\operatorname{Re} w) + q_H(\operatorname{Im} w) \ge 0$ for every $w \in \mathbb{C}^V$. A symmetric kernel $C$ is **conditionally negative semidefinite (CND)** if $q_C(z) \le 0$ for every $z \in \mathbb{R}^V$ with $\sum_{i \in V} z_i = 0$.

A finite labelled collection $\mathcal{F}$ of subsets $U_t \subseteq V$ is **laminar** if for all $t, u \in \mathcal{F}$, either $U_t \cap U_u = \emptyset$, $U_t \subseteq U_u$, or $U_u \subseteq U_t$ (distinct labels may share the same underlying subset).

We first record two self-contained lemmas from the two-copy laminar-kernel proof of Erdős Problem #126 (GPT-6 Astra / `tadamcz/erdos126` module `Erdos126_104usd_15h.lean`, and Bao 2026), reproduced here with full proofs so that this document is completely self-contained.

### Lemma 2.1 (Two-copy laminar matching; credited to GPT-6 Astra / Adamczewski 2026)
Let $V$ be a finite set with $n = |V| \ge 2$, and let $\mathcal{F}$ be a finite laminar collection of subsets of $V$, each of cardinality at least $2$. For each $i \in V$, let $A_i$ be a minimal support in $\mathcal{F}$ containing $i$, or $A_i := V$ if no support in $\mathcal{F}$ contains $i$. Then there exists an injection $H : V \to V \times \{0, 1\}$, written $H(i) = (h(i), \varepsilon_i)$, such that $h(i) \in A_i \setminus \{i\}$ for every $i \in V$. Consequently, every vertex appears as $h(i)$ for at most two $i \in V$, and for any nonnegative weights $w : \mathcal{F} \to \mathbb{R}_{\ge 0}$, the family kernel $M(i, j) := \sum_{t \in \mathcal{F} : i, j \in U_t} w(t)$ satisfies $M(i, h(i)) = M(i, i)$ for every $i \in V$.

*Proof.* Consider the bipartite graph with left part $V$, right part $V \times \{0, 1\}$, and edges joining $i \in V$ to $(j, \varepsilon)$ for all $j \in A_i \setminus \{i\}$ and $\varepsilon \in \{0, 1\}$. For any $X \subseteq V$, set $N(X) := \bigcup_{i \in X} (A_i \setminus \{i\})$; the right neighbourhood of $X$ has size $2|N(X)|$. We claim that the sets $\{A_i : i \in X \setminus N(X)\}$ are pairwise disjoint. Indeed, suppose $i, j \in X \setminus N(X)$ are distinct and $A_i \cap A_j \neq \emptyset$. By laminarity (noting $V$ contains every subset), either $A_i \subseteq A_j$ or $A_j \subseteq A_i$. If $A_i \subseteq A_j$, then $i \in A_j \setminus \{j\} \subseteq N(X)$, contradicting $i \in X \setminus N(X)$; symmetrically $A_j \subseteq A_i$ gives $j \in N(X)$, contradiction. Since each $A_i$ has $|A_i| \ge 2$, each punctured set $A_i \setminus \{i\}$ is nonempty; choosing one element from each $A_i \setminus \{i\}$ for $i \in X \setminus N(X)$ maps $X \setminus N(X)$ injectively into $N(X)$, because these sets are pairwise disjoint. Hence $|X \setminus N(X)| \le |N(X)|$, so $|X| = |X \cap N(X)| + |X \setminus N(X)| \le 2|N(X)|$. By Hall's marriage theorem, there is an injection $H : V \to V \times \{0, 1\}$ with $h(i) \in A_i \setminus \{i\}$. Finally, if $U_t \in \mathcal{F}$ contains $i$, then $U_t \cap A_i \ni i$; by minimality of $A_i$ and laminarity, $A_i \subseteq U_t$, hence $h(i) \in U_t$. Thus $M(i, h(i)) = M(i, i)$. $\square$

### Lemma 2.2 (CND geometry bound; credited to GPT-6 Astra / Adamczewski 2026)
Let $C : V \times V \to \mathbb{R}$ be symmetric and CND with $C(i, i) = 0$ for all $i \in V$, where $n = |V| \ge 2$. Set $\Sigma := \sum_{i, j \in V} C(i, j)$ and $h_i := 2n \sum_{j \in V} C(i, j) - \Sigma$. Then:
1. $h_i \ge 0$ for all $i \in V$;
2. $n^2 C(i, j) \le h_i + h_j$ for all $i, j \in V$;
3. $\sum_{i \in V} h_i = n \Sigma$.

*Proof.* Write $S_i := \sum_{j \in V} C(i, j)$, so $\sum_{i \in V} S_i = \Sigma$ and $\sum_{i \in V} h_i = 2n\Sigma - n\Sigma = n\Sigma$. For any $i \in V$, the vector $z := n e_i - \mathbf{1}$ has $\sum_k z_k = 0$, so
$$
0 \ge q_C(z) = n^2 C(i, i) - 2n S_i + \Sigma = -h_i,
$$
giving $h_i \ge 0$. For any $i, j \in V$, the vector $w := n(e_i + e_j) - 2\mathbf{1}$ has $\sum_k w_k = 0$, so
$$
0 \ge q_C(w) = n^2\bigl(C(i, i) + 2C(i, j) + C(j, j)\bigr) - 4n(S_i + S_j) + 4\Sigma = 2n^2 C(i, j) - 2(h_i + h_j),
$$
giving $n^2 C(i, j) \le h_i + h_j$. $\square$

We now prove our main abstract combinatorial engine.

### Theorem 1 (Graph-Coloured Laminar Kernel Theorem)
Let $V$ be a finite set of size $n \ge 2$, and let $P$ be a finite index set of size $r \ge 1$.
1. **(Matching-decomposed colour-graph version.)** Suppose that for each $p \in P$ we are given:
   - a finite colour set $X_p$ of size $m_p \ge 2$ and a colouring $\chi_p : V \to X_p$;
   - a simple loopless graph $G_p = (X_p, E_p)$ whose edge set partitions into $k_p$ matchings $E_p = M_{p, 1} \sqcup \dots \sqcup M_{p, k_p}$ with $1 \le k_p \le K$;
   - for each edge $e = \{u, v\} \in E_p$, a finite labelled collection $\mathcal{F}_{p, e}$ of subsets $U \subseteq V$ with $|U| \ge 2$, $\chi_p(U) \subseteq \{u, v\}$, and weights $w(U) \ge 0$, such that for each matching $\ell \in \{1, \dots, k_p\}$ the union $\mathcal{F}_{p, \ell} := \bigsqcup_{e \in M_{p, \ell}} \mathcal{F}_{p, e}$ is laminar on $V$.

   Define $M_{p, \ell}(i, j) := \sum_{U \in \mathcal{F}_{p, \ell}} w(U)\mathbf{1}_U(i)\mathbf{1}_U(j)$, $M_p := \sum_{\ell=1}^{k_p} M_{p, \ell}$,
   $$
   R_p(i, j) := \mathbf{1}_{\chi_p(i) = \chi_p(j)} M_p(i, j), \qquad C_p(i, j) := \mathbf{1}_{\chi_p(i) \neq \chi_p(j)} M_p(i, j),
   $$
   and $R := \sum_{p \in P} R_p$, $C := \sum_{p \in P} C_p$. Assume $C$ is CND and $R(i, j) < C(i, j)$ for all distinct $i, j \in V$. Setting $m_{\min} := \min_{p \in P} m_p \ge 2$:
   - **(a) General bound:** $n \le 3 K \frac{m_{\min}}{m_{\min} - 1} r^2$.
   - **(b) Bipartite or uniform-$m$ bound:** If either every $G_p$ is bipartite, or $m_p = m$ is independent of $p$, then $n \le 3 K r^2$.

2. **(Complete-graph single-family version.)** Fix an integer $q \ge 2$. Suppose that for each $p \in P$ we are given a colouring $\chi_p : V \to X_p$ with $|X_p| = q$ and a single finite laminar collection $\mathcal{F}_p$ of subsets $U \subseteq V$ with $|U| \ge 2$ and weights $w(U) \ge 0$. Set $M_p(i, j) := \sum_{U \in \mathcal{F}_p} w(U)\mathbf{1}_U(i)\mathbf{1}_U(j)$,
   $$
   R_p(i, j) := (q - 1)\mathbf{1}_{\chi_p(i) = \chi_p(j)} M_p(i, j), \qquad C_p(i, j) := \mathbf{1}_{\chi_p(i) \neq \chi_p(j)} M_p(i, j),
   $$
   and $R := \sum_{p \in P} R_p$, $C := \sum_{p \in P} C_p$. If $C$ is CND and $R(i, j) < C(i, j)$ for all distinct $i, j \in V$, then
   $$
   n \le 3(q - 1) r^2.
   $$

*Proof.* Set $Q_p := R_p - C_p$ and $Q := \sum_{p \in P} Q_p = R - C$.

**Positive semidefiniteness of $Q_p$ and $Q$.**
- In Part 1, for each $e = \{u, v\} \in E_p$ and $U \in \mathcal{F}_{p, e}$, since $\chi_p(U) \subseteq \{u, v\}$ we have for every $z \in \mathbb{R}^V$,
  $$
  \sum_{i, j \in U} w(U)\bigl(\mathbf{1}_{\chi_p(i) = \chi_p(j)} - \mathbf{1}_{\chi_p(i) \neq \chi_p(j)}\bigr) z_i z_j
  = w(U)\!\left(\sum_{i \in U, \, \chi_p(i) = u} z_i - \sum_{i \in U, \, \chi_p(i) = v} z_i\right)^2 \ge 0.
  $$
  Summing over $e \in E_p$ and $U \in \mathcal{F}_{p, e}$ shows $Q_p$ is real symmetric PSD.
- In Part 2, for each $U \in \mathcal{F}_p$ and $z \in \mathbb{R}^V$, setting $s_u := \sum_{i \in U, \, \chi_p(i) = u} z_i$ for $u \in X_p$, we have
  $$
  \sum_{i, j \in U} w(U)\bigl((q - 1)\mathbf{1}_{\chi_p(i) = \chi_p(j)} - \mathbf{1}_{\chi_p(i) \neq \chi_p(j)}\bigr) z_i z_j
  = w(U)\!\left((q - 1)\sum_{u \in X_p} s_u^2 - \sum_{\substack{u, v \in X_p \\ u \neq v}} s_u s_v\right)
  = w(U) \sum_{\{u, v\} \in \binom{X_p}{2}} (s_u - s_v)^2 \ge 0.
  $$
  Summing over $U \in \mathcal{F}_p$ shows $Q_p$ is real symmetric PSD.

In both parts, $Q = \sum_{p \in P} Q_p$ is real symmetric PSD, $C(i, i) = 0$, $Q(i, i) = R(i, i)$, and $Q(i, j) = R(i, j) - C(i, j) < 0$ for all $i \neq j$. Write
$$
\Sigma := \sum_{i, j \in V} C(i, j), \qquad T := \operatorname{tr}(Q) = \sum_{i \in V} R(i, i).
$$
Since $n \ge 2$ and $C(i, j) > R(i, j) \ge 0$ for $i \neq j$, we have $\Sigma > 0$. Testing $Q \succeq 0$ on $\mathbf{1}$ gives
$$
0 \le \mathbf{1}^T Q \mathbf{1} = T + \sum_{i \neq j} Q(i, j) = \sum_{i, j \in V} R(i, j) - \Sigma,
$$
whence both $\sum_{i \neq j} |Q(i, j)| = -\sum_{i \neq j} Q(i, j) \le T$ and $\Sigma \le \sum_{i, j \in V} R(i, j)$.

**Step 1 (Character-averaging spectral budget).** Fix $p \in P$ and identify $X_p$ with $\mathbb{Z}/m_p\mathbb{Z}$ (with $m_p = q$ in Part 2). For each $k \in \{1, \dots, m_p - 1\}$, define the unit-modulus vector $\omega_k \in \mathbb{C}^V$ by $(\omega_k)_i := e^{2\pi i k \chi_p(i) / m_p}$. Because $Q - Q_p = \sum_{p' \neq p} Q_{p'}$ is real symmetric PSD, we have $\omega_k^* Q_p \omega_k \le \omega_k^* Q \omega_k$ for every $k$. By root-of-unity orthogonality, for all $a, b \in \mathbb{Z}/m_p\mathbb{Z}$,
$$
\frac{1}{m_p - 1} \sum_{k=1}^{m_p - 1} e^{2\pi i k(b - a)/m_p} =
\begin{cases}
1 & \text{if } a = b, \\
-\frac{1}{m_p - 1} & \text{if } a \neq b.
\end{cases}
$$
Averaging $\omega_k^* Q_p \omega_k \le \omega_k^* Q \omega_k$ over $k = 1, \dots, m_p - 1$ yields, on the left-hand side (using $Q_p = R_p - C_p$, with $R_p$ supported on $\chi_p(i) = \chi_p(j)$ and $C_p$ on $\chi_p(i) \neq \chi_p(j)$),
$$
\frac{1}{m_p - 1} \sum_{k=1}^{m_p - 1} \omega_k^* Q_p \omega_k
= \sum_{i, j \in V} R_p(i, j) + \frac{1}{m_p - 1} \sum_{i, j \in V} C_p(i, j),
$$
and on the right-hand side (using $Q(i, j) < 0$ for $i \neq j$ and $\sum_{i \neq j} |Q(i, j)| \le T$),
$$
\frac{1}{m_p - 1} \sum_{k=1}^{m_p - 1} \omega_k^* Q \omega_k
= T + \sum_{i \neq j} \!\left(\mathbf{1}_{\chi_p(i) = \chi_p(j)} - \frac{1}{m_p - 1}\mathbf{1}_{\chi_p(i) \neq \chi_p(j)}\right) Q(i, j)
\le T + \frac{1}{m_p - 1} \sum_{i \neq j} |Q(i, j)| \le \frac{m_p}{m_p - 1} T.
$$
Thus for every $p \in P$,
$$
\sum_{i, j \in V} R_p(i, j) + \frac{1}{m_p - 1} \sum_{i, j \in V} C_p(i, j) \le \frac{m_p}{m_p - 1} T. \tag{1}
$$
- Dropping the nonnegative term $\frac{1}{m_p - 1}\sum C_p$ and noting $\frac{m_p}{m_p - 1} \le \frac{m_{\min}}{m_{\min} - 1}$, summing (1) over $p \in P$ gives
  $$
  \Sigma \le \sum_{i, j \in V} R(i, j) \le \frac{m_{\min}}{m_{\min} - 1} r T. \tag{2a}
  $$
- If $m_p = m$ for all $p \in P$ (including all of Part 2 with $m = q$), summing (1) over $p \in P$ and using $\sum R \ge \Sigma$ gives
  $$
  \frac{m}{m - 1}\Sigma = \Sigma + \frac{1}{m - 1}\Sigma \le \sum_{i, j \in V} R(i, j) + \frac{1}{m - 1}\Sigma \le \frac{m}{m - 1} r T \implies \Sigma \le r T. \tag{2b}
  $$
- If every $G_p$ is bipartite (in Part 1), let $\tau_p : X_p \to \{-1, +1\}$ be a proper $2$-colouring of $G_p$ and set $v_i := \tau_p(\chi_p(i)) \in \{-1, +1\}$. Every $U \in \mathcal{F}_{p, e}$ has $\chi_p(U) \subseteq e$, so $\tau_p(\chi_p(i)) = -\tau_p(\chi_p(j))$ whenever $i, j \in U$ have $\chi_p(i) \neq \chi_p(j)$, and $+1$ when $\chi_p(i) = \chi_p(j)$. Therefore
  $$
  \sum_{i, j \in V}\bigl(R_p(i, j) + C_p(i, j)\bigr) = v^T Q_p v \le v^T Q v = T + \sum_{i \neq j} v_i v_j Q(i, j) \le T + \sum_{i \neq j} |Q(i, j)| \le 2 T.
  $$
  Summing over $p \in P$ and using $\sum R \ge \Sigma$ yields $2\Sigma \le \sum_{i, j}(R + C) \le 2r T$, so again $\Sigma \le r T$.

In particular, $\Sigma > 0$ forces $T > 0$.

**Step 2 (Two-copy laminar matching budget).** By Lemma 2.2, there exist $h_i \ge 0$ ($i \in V$) with $n^2 C(i, j) \le h_i + h_j$ for all $i, j \in V$ and $\sum_{i \in V} h_i = n\Sigma$.
- In Part 1, fix $p \in P$ and $\ell \in \{1, \dots, k_p\}$. Applying Lemma 2.1 to the laminar family $\mathcal{F}_{p, \ell}$ gives a map $h : V \to V$ with $h(i) \neq i$, every vertex hit at most twice, and $M_{p, \ell}(i, i) = M_{p, \ell}(i, h(i))$. For each $i \in V$, setting $j = h(i) \neq i$:
  - if $\chi_p(i) \neq \chi_p(j)$, then $M_{p, \ell}(i, j) \le C_p(i, j) \le C(i, j)$;
  - if $\chi_p(i) = \chi_p(j)$, then $M_{p, \ell}(i, j) \le R_p(i, j) \le R(i, j) < C(i, j)$.
  Hence $M_{p, \ell}(i, i) \le C(i, h(i))$ for every $i \in V$, so
  $$
  n^2 \sum_{i \in V} M_{p, \ell}(i, i) \le \sum_{i \in V} n^2 C(i, h(i)) \le \sum_{i \in V} (h_i + h_{h(i)}) \le 3 \sum_{i \in V} h_i = 3 n \Sigma.
  $$
  Dividing by $n$ and summing over $\ell = 1, \dots, k_p \le K$ and $p \in P$ gives $n T \le 3 K r \Sigma$.
- In Part 2, fix $p \in P$ and apply Lemma 2.1 to $\mathcal{F}_p$, yielding $h : V \to V$ with $h(i) \neq i$, every vertex hit at most twice, and $M_p(i, i) = M_p(i, h(i))$. For $j = h(i) \neq i$:
  - if $\chi_p(i) \neq \chi_p(j)$, then $R_p(i, i) = (q - 1)M_p(i, j) = (q - 1)C_p(i, j) \le (q - 1)C(i, j)$;
  - if $\chi_p(i) = \chi_p(j)$, then $R_p(i, i) = (q - 1)M_p(i, j) = R_p(i, j) \le R(i, j) < C(i, j) \le (q - 1)C(i, j)$ (as $q \ge 2$).
  Summing over $i \in V$ via Lemma 2.2 gives $n \sum_{i \in V} R_p(i, i) \le 3(q - 1)\Sigma$, and summing over $p \in P$ gives $n T \le 3(q - 1) r \Sigma$.

**Conclusion.** Combining Step 1 and Step 2 and dividing by $T\Sigma > 0$ yields $n \le 3K\frac{m_{\min}}{m_{\min}-1}r^2$ in Part 1(a), $n \le 3K r^2$ in Part 1(b), and $n \le 3(q - 1)r^2$ in Part 2. $\square$

---

## 3. Exact CND Characterization of Quadratic Logarithmic Kernels (Theorem 5)

### Theorem 5 (Sharp CND threshold for $\log(x^2 + cxy + y^2)$)
Let $c > -2$ be real. The symmetric kernel $L_c(x, y) := \log(x^2 + cxy + y^2)$ on $(0, \infty) \times (0, \infty)$ is conditionally negative semidefinite (for every finite tuple of positive reals $x_1, \dots, x_n$) **if and only if** $c \in (-2, 2]$.

*Proof.*
**Sufficiency ($c \in (-2, 2]$).** Let $x_1, \dots, x_n > 0$ and $z_1, \dots, z_n \in \mathbb{R}$ with $\sum_{i=1}^n z_i = 0$. Define $H_{ij} := \frac{x_i x_j}{(x_i + x_j)^2}$. By $(x_i - x_j)^2 \ge 0$, we have $0 < H_{ij} \le \frac{1}{4}$. Write
$$
x_i^2 + c x_i x_j + x_j^2 = (x_i + x_j)^2\bigl(1 - (2 - c)H_{ij}\bigr).
$$
Since $c \in (-2, 2]$, we have $0 \le 2 - c < 4$, so $0 \le (2 - c)H_{ij} \le \frac{2 - c}{4} < 1$. Expanding $\log(1 - u) = -\sum_{m=1}^\infty u^m/m$ (uniformly and absolutely convergent for $u \in [0, (2-c)/4]$) gives
$$
L_c(x_i, x_j) = 2 \log(x_i + x_j) - \sum_{m=1}^\infty \frac{(2 - c)^m}{m} H_{ij}^m. \tag{3}
$$
For the first term, set $\rho_i := (x_i - 1)/(x_i + 1) \in (-1, 1)$; then $1 - \rho_i \rho_j = \frac{2(x_i + x_j)}{(x_i + 1)(x_j + 1)}$, so
$$
\log(x_i + x_j) = \log(x_i + 1) + \log(x_j + 1) - \log 2 - \sum_{\ell=1}^\infty \frac{\rho_i^\ell \rho_j^\ell}{\ell}.
$$
Since $\sum_i z_i = 0$, the first three terms vanish in the quadratic form, and absolute convergence ($\max_i |\rho_i| < 1$) justifies interchanging the finite sum with the series, giving $\sum_{i, j} z_i z_j \log(x_i + x_j) = -\sum_{\ell=1}^\infty \frac{1}{\ell}\bigl(\sum_i z_i \rho_i^\ell\bigr)^2 \le 0$.

For each $m \ge 1$, the elementary Gamma integral $\int_0^\infty t^{2m-1} e^{-st}\,dt = \frac{(2m-1)!}{s^{2m}}$ ($s > 0$) gives
$$
H_{ij}^m = \frac{x_i^m x_j^m}{(x_i + x_j)^{2m}} = \frac{1}{(2m-1)!}\int_0^\infty t^{2m-1} (x_i^m e^{-t x_i})(x_j^m e^{-t x_j})\,dt.
$$
Each integrand is bounded by $t^{2m-1} (\max_k x_k)^{2m} e^{-2(\min_k x_k)t} \in L^1(0, \infty)$, so interchanging the finite sum with the integral yields
$$
\sum_{i, j=1}^n z_i z_j H_{ij}^m = \frac{1}{(2m-1)!} \int_0^\infty t^{2m-1} \!\left(\sum_{i=1}^n z_i x_i^m e^{-t x_i}\right)^2 dt \ge 0.
$$
Multiplying by $-(2-c)^m / m \le 0$ and summing (3) over $m \ge 1$ (justified by absolute convergence) gives $\sum_{i, j} z_i z_j L_c(x_i, x_j) \le 0$.

**Necessity ($c > 2$).** Write $c = 2\cosh\beta$ with $\beta := \operatorname{arccosh}(c/2) > 0$, and put $x_i = e^{s_i}$ ($s_i \in \mathbb{R}$). For $\sum_i z_i = 0$, the terms $s_i + s_j$ drop out of $L_c(e^{s_i}, e^{s_j}) = s_i + s_j + g_c(s_i - s_j)$, where
$$
g_c(t) := \log(2\cosh t + 2\cosh\beta) = \log 4 + \log\cosh\!\left(\frac{t + \beta}{2}\right) + \log\cosh\!\left(\frac{t - \beta}{2}\right).
$$
Its second derivative is $g_c''(t) = f(t + \beta) + f(t - \beta)$, where $f(t) := \frac{1}{4\cosh^2(t/2)}$. We compute $\widehat{f}(\xi) := \int_{-\infty}^\infty f(t) e^{-i\xi t}\,dt$ for $\xi \in \mathbb{R} \setminus \{0\}$ by integrating $F(w) := \frac{e^{-i\xi w}}{4\cosh^2(w/2)}$ around the rectangle $[-M, M] \times [0, 2\pi]$. Since $\cosh((t + 2\pi i)/2) = -\cosh(t/2)$, the top edge contributes $-e^{2\pi\xi} \int_{-M}^M F(t)\,dt$, and the vertical edges vanish exponentially as $M \to \infty$ because $|\cosh((\pm M + iy)/2)| \ge \sinh(M/2)$. The unique pole inside the rectangle is a double pole at $w = \pi i$; writing $w = \pi i + u$ gives $4\cosh^2((\pi i + u)/2) = -4\sinh^2(u/2) = -u^2(1 + O(u^2))$ and $e^{-i\xi(\pi i + u)} = e^{\pi\xi}(1 - i\xi u + O(u^2))$, so $\operatorname{Res}_{w = \pi i} F(w) = i\xi e^{\pi\xi}$. By Cauchy's residue theorem, $(1 - e^{2\pi\xi})\widehat{f}(\xi) = 2\pi i(i\xi e^{\pi\xi}) = -2\pi\xi e^{\pi\xi}$, hence $\widehat{f}(\xi) = \frac{\pi\xi}{\sinh(\pi\xi)}$ (and $\widehat{f}(0) = 1$). By shift invariance,
$$
\widehat{g_c''}(\xi) = (e^{i\beta\xi} + e^{-i\beta\xi})\widehat{f}(\xi) = \frac{2\pi\xi\cos(\beta\xi)}{\sinh(\pi\xi)}.
$$
Set $\xi_0 := \pi / \beta > 0$, so $\cos(\beta\xi_0) = -1$ and $\widehat{g_c''}(\xi_0) = -\frac{2\pi\xi_0}{\sinh(\pi\xi_0)} < 0$. For $\alpha > 0$, define the even Schwartz function $h_\alpha(t) := e^{-\alpha t^2}\cos(\xi_0 t)$ and its odd derivative $\psi_\alpha(t) := h_\alpha'(t)$, which satisfies $\int_{-\infty}^\infty \psi_\alpha(t)\,dt = 0$. Since $|g_c(s - t)| \le |s| + |t| + C$, the double integral $I(\alpha) := \iint_{\mathbb{R}^2} \psi_\alpha(s)\psi_\alpha(t) g_c(s - t)\,ds\,dt$ converges absolutely. Integrating by parts in $s$ and then in $t$ (all boundary terms vanish exponentially, and $\partial_t g_c'(s - t) = -g_c''(s - t)$) and applying Plancherel's theorem (as $g_c'', \widehat{g_c''} \in L^1(\mathbb{R})$) gives
$$
I(\alpha) = -\iint_{\mathbb{R}^2} h_\alpha(s) h_\alpha(t) g_c''(s - t)\,ds\,dt
= -\frac{1}{2\pi} \int_{-\infty}^\infty |\widehat{h_\alpha}(\xi)|^2 \widehat{g_c''}(\xi)\,d\xi.
$$
Directly, $\widehat{h_\alpha}(\xi) = \frac{1}{2}\sqrt{\frac{\pi}{\alpha}}\bigl(e^{-(\xi - \xi_0)^2/(4\alpha)} + e^{-(\xi + \xi_0)^2/(4\alpha)}\bigr)$. Setting $K_\alpha(u) := (2\pi\alpha)^{-1/2} e^{-u^2/(2\alpha)}$ (an approximate identity with $\int K_\alpha = 1$), we have
$$
\frac{1}{2\pi}|\widehat{h_\alpha}(\xi)|^2 = \frac{\sqrt{2\pi}}{8\sqrt{\alpha}}\Bigl(K_\alpha(\xi - \xi_0) + K_\alpha(\xi + \xi_0) + 2 e^{-\xi_0^2/(2\alpha)} K_\alpha(\xi)\Bigr).
$$
Because $\widehat{g_c''}$ is bounded, continuous, and even, letting $\alpha \to 0^+$ yields
$$
\lim_{\alpha \to 0^+} \frac{4\sqrt{\alpha}}{\sqrt{2\pi}}\, I(\alpha) = -\widehat{g_c''}(\xi_0) = \frac{2\pi\xi_0}{\sinh(\pi\xi_0)} > 0.
$$
Fix $\alpha > 0$ with $I(\alpha) > 0$. By dominated convergence, choose $R > 0$ so that $I_R := \iint_{[-R, R]^2} \psi_\alpha(s)\psi_\alpha(t) g_c(s - t)\,ds\,dt > 0$. For any integer $M \ge 1$, take the symmetric grid $s_k := -R + \frac{2R k}{2M}$ ($k = 0, \dots, 2M$), $x_k := e^{s_k} > 0$, and $z_k := \psi_\alpha(s_k)$. Because $\psi_\alpha$ is odd and the grid is symmetric about $0$, we have $\sum_{k=0}^{2M} z_k = 0$ identically, while $(R/M)^2 \sum_{k, \ell} z_k z_\ell g_c(s_k - s_\ell) \to I_R > 0$ as $M \to \infty$. Thus for large $M$, $\sum_{k, \ell} z_k z_\ell L_c(x_k, x_\ell) > 0$, proving $L_c$ is not CND. $\square$

### Corollary 5.1 (CND of $\log \Phi_d(x, y)$)
For every integer $d \ge 2$ and all positive reals $x_1, \dots, x_n > 0$, the matrix $L_{ij} := \log \Phi_d(x_i, x_j)$ is CND.

*Proof.* For $d = 2$, $\Phi_2(x, y) = x + y$, which is $\frac{1}{2} L_2(x, y)$. For $d \ge 3$, the primitive $d$-th roots of unity come in complex conjugate pairs $e^{\pm 2\pi i k / d}$ ($1 \le k < d/2$, $\gcd(k, d) = 1$), so
$$
\Phi_d(x, y) = \prod_{\substack{1 \le k < d/2 \\ \gcd(k, d) = 1}} \!\left(x^2 - 2\cos\!\left(\frac{2\pi k}{d}\right) xy + y^2\right).
$$
Each coefficient $c_k := -2\cos(2\pi k / d)$ lies in $(-2, 2)$, so $\log \Phi_d = \sum_k L_{c_k}$ is a sum of CND kernels by Theorem 5, hence CND. $\square$

---

## 4. Valuation Stratification, Wu's $E_2(k)$, and All Cyclotomic Forms (Theorems 2 and 3)

For any prime $p$ and $a \in \mathbb{Z}_{>0}$, write $v_p(a)$ for its $p$-adic valuation and $u_p(a) := a / p^{v_p(a)}$ for its $p$-free unit part. Observe first that the gcd logarithm kernel is PSD.

### Lemma 4.1 (PSD of $\log \gcd$)
For any finite tuple of positive integers $a_1, \dots, a_n$ and any prime $p$, the kernel $G^{(p)}_{ij} := \min(v_p(a_i), v_p(a_j))\log p$ is PSD. Consequently, $G_{ij} := \log\gcd(a_i, a_j) = \sum_p G^{(p)}_{ij}$ is PSD.

*Proof.* Since $\min(\alpha, \beta) = \sum_{m=1}^\infty \mathbf{1}_{\alpha \ge m}\mathbf{1}_{\beta \ge m}$, we have $q_{G^{(p)}}(z) = (\log p)\sum_{m=1}^\infty \bigl(\sum_{i : v_p(a_i) \ge m} z_i\bigr)^2 \ge 0$ for all $z \in \mathbb{R}^n$. $\square$

For every $d \ge 2$ and $a, b \in \mathbb{Z}_{>0}$, set the reduced homogeneous cyclotomic value
$$
\widetilde{\Phi}_d(a, b) := \frac{\Phi_d(a, b)}{\gcd(a, b)^{\varphi(d)}} = \Phi_d\!\left(\frac{a}{\gcd(a, b)}, \frac{b}{\gcd(a, b)}\right) \in \mathbb{Z}_{>0}.
$$
Notice that $\Phi_d(x, y) = \Phi_d(y, x)$ for all $d \ge 2$ (for $d = 2$ trivially; for $d \ge 3$ because the primitive $d$-th roots are closed under inversion $\zeta \mapsto \zeta^{-1}$ and $\varphi(d)$ is even).

### Lemma 4.2 (Exact $p$-adic valuation classification of $\widetilde{\Phi}_d(a, b)$)
Let $d \ge 2$, let $p$ be a prime, and let $a, b \in \mathbb{Z}_{>0}$ with $u := u_p(a)$ and $v := u_p(b)$.
1. If $v_p(a) \neq v_p(b)$, then $v_p(\widetilde{\Phi}_d(a, b)) = 0$.
2. Suppose $v_p(a) = v_p(b)$, so $v_p(\widetilde{\Phi}_d(a, b)) = v_p(\Phi_d(u, v))$ with $p \nmid uv$. Write $d = p^e d'$ with $e = v_p(d) \ge 0$ and $p \nmid d'$.
   - **(Case A: $p \nmid d$ and $p \not\equiv 1 \pmod d$.)** $v_p(\Phi_d(u, v)) = 0$ (including $u = v$).
   - **(Case B: $p \equiv 1 \pmod d$, hence $p \nmid d$.)** The polynomial $X^d - 1$ splits in $\mathbb{Z}_p$ into $d$ roots forming a cyclic subgroup $\mu_d(\mathbb{Z}_p) = \langle \zeta \rangle$ of order $d$ whose elements are pairwise incongruent modulo $p$. For $u = v$, $v_p(\Phi_d(u, u)) = 0$. For all $u, v$,
     $$
     v_p(\Phi_d(u, v)) = \sum_{m=1}^\infty \mathbf{1}_{\exists s \in (\mathbb{Z}/d\mathbb{Z})^\times :\, u \equiv \zeta^s v \pmod{p^m}}. \tag{4}
     $$
   - **(Case C: $d = p^e \ge 3$ is a prime power, i.e., $e \ge 1$ and $d' = 1$.)** For all $u, v$ (including $u = v$),
     $$
     v_p(\Phi_{p^e}(u, v)) = \mathbf{1}_{u \equiv v \pmod p}. \tag{5}
     $$
     (When $p = 2$ and $e \ge 2$, both $u, v$ are odd, so $u \equiv v \pmod 2$ always holds and $v_2(\Phi_{2^e}(u, v)) = 1$.)
   - **(Case D: $p \mid d$ with $e \ge 1$ and $d' > 1$.)** If $p \not\equiv 1 \pmod{d'}$, then $v_p(\Phi_d(u, v)) = 0$ always. If $p \equiv 1 \pmod{d'}$ (note this forces $p$ odd, since $2 \not\equiv 1 \pmod{d'}$ for $d' > 1$), then $v_p(\Phi_d(u, u)) = 0$, and for all $u, v$,
     $$
     v_p(\Phi_d(u, v)) = \mathbf{1}_{\operatorname{ord}_p(u v^{-1}) = d'}. \tag{6}
     $$
   - **(Case E: $d = 2$ and $p = 2$.)** Since $u, v$ are odd, $2 \mid u + v$ always, and $v_2(u + v) = 1 + \sum_{m=2}^\infty \mathbf{1}_{u \equiv -v \pmod{2^m}}$.

*Proof.*
(1) By symmetry assume $\alpha := v_p(a) < v_p(b) =: \beta$. Then $\Phi_d(a, b)/p^{\varphi(d)\alpha} = \Phi_d(u, p^{\beta - \alpha} v) \equiv \Phi_d(u, 0) = u^{\varphi(d)} \not\equiv 0 \pmod p$, so $v_p(\widetilde{\Phi}_d(a, b)) = 0$.

(2) Now assume $v_p(a) = v_p(b)$, and let $t := u v^{-1} \in \mathbb{Z}_p^\times$. Since $\Phi_d(u, v) = v^{\varphi(d)}\Phi_d(t)$, we have $v_p(\Phi_d(u, v)) = v_p(\Phi_d(t))$. Case E is immediate since $u, v$ are odd.

For $p \nmid d$ (Cases A and B): $X^d - 1 = \prod_{k \mid d} \Phi_k(X)$ has derivative $d X^{d-1}$, which is nonvanishing on $(\mathbb{Z}/p\mathbb{Z})^\times$, so $X^d - 1$ is separable modulo $p$. Hence if $p \mid \Phi_d(t)$, then $t^d \equiv 1 \pmod p$ while $t^k \not\equiv 1 \pmod p$ for every proper divisor $k \mid d$, i.e., $\operatorname{ord}_p(t) = d$, which forces $d \mid (p - 1)$. This proves Case A. In Case B ($p \equiv 1 \pmod d$), $X^d - 1$ splits into $d$ distinct linear factors modulo $p$, so by Hensel's lemma it splits over $\mathbb{Z}_p$ into $\mu_d(\mathbb{Z}_p) = \langle \zeta \rangle$ with pairwise distinct reductions modulo $p$, and $\Phi_d(X) = \prod_{s \in (\mathbb{Z}/d\mathbb{Z})^\times} (X - \zeta^s)$ in $\mathbb{Z}_p[X]$. At most one factor $t - \zeta^s$ is divisible by $p$ (otherwise $p \mid (\zeta^s - \zeta^{s'})$, contradiction), so $v_p(\Phi_d(t)) = \sum_{s \in (\mathbb{Z}/d\mathbb{Z})^\times} v_p(t - \zeta^s)$, which equals (4). At $u = v$ ($t = 1$), $\Phi_d(1)$ divides $d$ (in fact $\Phi_d(1) \in \{1, q\}$ for a prime $q \mid d$), so $p \nmid \Phi_d(1)$ and $v_p(\Phi_d(u, u)) = 0$.

For $p \mid d$ with $d \ge 3$ (Cases C and D): write $U := u^{p^{e-1}}$, $V := v^{p^{e-1}}$, $T := t^{p^{e-1}} = U/V \in \mathbb{Z}_p^\times$. By the standard cyclotomic identity $\Phi_{p^e d'}(X) = \Phi_{p d'}(X^{p^{e-1}}) = \Phi_{d'}(X^{p^e}) / \Phi_{d'}(X^{p^{e-1}})$, we have $\Phi_d(t) = \Phi_{d'}(T^p) / \Phi_{d'}(T)$.
- If $p = 2$ and $d' = 1$ (so $d = 2^e$ with $e \ge 2$): $U = u^{2^{e-1}}$ and $V = v^{2^{e-1}}$ are odd squares, so $U \equiv V \equiv 1 \pmod 8$, hence $\Phi_{2^e}(u, v) = U + V \equiv 2 \pmod 8$ and $v_2(\Phi_{2^e}(u, v)) = 1$ always (including $u = v$).
- If $p = 2$ and $d' > 1$: $d'$ is odd, and $T \equiv 1 \pmod 2$. Since $2 \nmid d'$, as above $2 \mid \Phi_{d'}(T)$ would force $\operatorname{ord}_2(T) = d' > 1$, impossible in $(\mathbb{Z}/2\mathbb{Z})^\times = \{1\}$. Thus $2 \nmid \Phi_{d'}(T)$ and $2 \nmid \Phi_{d'}(T^2)$, so $v_2(\Phi_d(t)) = 0$.
- If $p$ is odd: since $\Phi_{d'}(T^p) \equiv \Phi_{d'}(T)^p \pmod p$, we have $p \mid \Phi_d(t)$ only if $p \mid \Phi_{d'}(T)$. If $d' = 1$, then $\Phi_1(T) = T - 1$, so $p \mid \Phi_1(T)$ holds iff $\operatorname{ord}_p(T) = 1 = d'$ (and $p \equiv 1 \pmod 1$ holds trivially); if $d' \ge 2$, then Cases A–B applied to $d'$ (as $p \nmid d'$) give that $p \mid \Phi_{d'}(T)$ holds iff $p \equiv 1 \pmod{d'}$ and $\operatorname{ord}_p(T) = d'$. By Fermat's little theorem, $T = t^{p^{e-1}} \equiv t \pmod p$, so $\operatorname{ord}_p(T) = \operatorname{ord}_p(t)$. Thus if $p \not\equiv 1 \pmod{d'}$ or $\operatorname{ord}_p(t) \neq d'$, then $v_p(\Phi_d(t)) = 0$. Now suppose $p \equiv 1 \pmod{d'}$ and $\operatorname{ord}_p(t) = d'$.
  - On the diagonal ($u = v$, $T = 1$): if $d' = 1$ then $\Phi_{p^e}(1) = p$ has $v_p = 1$; if $d' > 1$ then $\operatorname{ord}_p(1) = 1 \neq d'$, so $v_p = 0$.
  - Off the diagonal ($u \neq v$, so $T \neq 1$, because $u, v > 0$ and $u^{p^{e-1}} = v^{p^{e-1}}$ implies $u = v$): let $\eta \in \mathbb{Z}_p^\times$ be the unique root of $\Phi_{d'}$ with $T \equiv \eta \pmod p$. Notice $T \neq \eta$: if $d' = 1$ then $\eta = 1 \neq T$; if $d' = 2$ then $\eta = -1 < 0 < T$; if $d' \ge 3$ then $\eta \notin \mathbb{Q}$ since $\Phi_{d'}$ is irreducible over $\mathbb{Q}$ of degree $\varphi(d') \ge 2$. Hence we may write $T = \eta(1 + p^\gamma w)$ with finite $\gamma \ge 1$ and $w \in \mathbb{Z}_p^\times$. Because $p \nmid d'$, $\eta$ is the unique root of $\Phi_{d'}$ congruent to $T$ modulo $p$, so $v_p(\Phi_{d'}(T)) = v_p(T - \eta) = \gamma$. Since $\eta^{d'} = 1$ and $p \equiv 1 \pmod{d'}$, we have $\eta^p = \eta$, and by the binomial expansion for odd $p \ge 3$ and $\gamma \ge 1$,
    $$
    T^p - \eta = \eta\left((1 + p^\gamma w)^p - 1\right) = \eta\left(p^{\gamma + 1} w + \binom{p}{2} p^{2\gamma} w^2 + \sum_{j=3}^p \binom{p}{j} p^{j\gamma} w^j\right).
    $$
    Here $v_p(\binom{p}{2} p^{2\gamma}) = 1 + 2\gamma \ge \gamma + 2$ and $v_p(\binom{p}{j} p^{j\gamma}) \ge j\gamma \ge 3\gamma \ge \gamma + 2$ for $j \ge 3$. Hence $v_p(T^p - \eta) = \gamma + 1$, so $v_p(\Phi_{d'}(T^p)) = \gamma + 1$ and $v_p(\Phi_d(t)) = (\gamma + 1) - \gamma = 1$. This proves (5) and (6). $\square$

### Lemma 4.3 (Strict separation for all cyclotomic forms)
For every $d \ge 2$ and all distinct positive integers $a, b$,
$$
|a - b|^{\varphi(d)} < \Phi_d(a, b), \qquad \text{hence} \qquad \log\frac{|a - b|}{\gcd(a, b)} < \frac{1}{\varphi(d)} \log \widetilde{\Phi}_d(a, b).
$$

*Proof.* For $d = 2$, $|a - b| < a + b$. For $d \ge 3$, every factor in $\Phi_d(a, b) = \prod_{1 \le k < d/2,\, \gcd(k, d)=1} (a^2 - 2\cos(2\pi k/d)ab + b^2)$ satisfies $a^2 - 2\cos(2\pi k/d)ab + b^2 > a^2 - 2ab + b^2 = |a - b|^2$ because $\cos(2\pi k/d) < 1$ and $ab > 0$. Multiplying over the $\varphi(d)/2$ factors gives $|a - b|^{\varphi(d)} < \Phi_d(a, b)$. Dividing by $\gcd(a, b)^{\varphi(d)}$ and taking logarithms gives the second inequality. $\square$

### Lemma 4.4 (Explicit matching decomposition of the unitary Cayley graph $G_m$)
For $m \ge 2$, let $G_m$ be the simple $\varphi(m)$-regular graph on $\mathbb{Z}/m\mathbb{Z}$ with edge set $E(G_m) := \{\{x, y\} : x - y \in (\mathbb{Z}/m\mathbb{Z})^\times\}$.
1. If $m$ is even, $G_m$ is bipartite (with bipartition $x \mapsto (-1)^x$) and $E(G_m)$ partitions into $\varphi(m)$ perfect matchings $M_s := \{\{x, x + s\} : x \in \mathbb{Z}/m\mathbb{Z} \text{ even}\}$ ($s \in (\mathbb{Z}/m\mathbb{Z})^\times$).
2. If $m \ge 3$ is odd, $E(G_m)$ partitions into $\frac{3}{2}\varphi(m)$ matchings.

*Proof.* (1) When $m$ is even, every $s \in (\mathbb{Z}/m\mathbb{Z})^\times$ is odd, so every edge joins an even and an odd vertex. Each $M_s$ is a perfect matching, and every edge $\{x, y\}$ (with $x$ even, $y$ odd) belongs to the unique matching $M_{y - x}$.
(2) When $m \ge 3$ is odd, the units $(\mathbb{Z}/m\mathbb{Z})^\times$ partition into $\frac{1}{2}\varphi(m)$ pairs $\{s, -s\}$ ($1 \le s < m/2$, $\gcd(s, m) = 1$). Since $\gcd(s, m) = 1$, the edges $\{\{x, x + s\} : x \in \mathbb{Z}/m\mathbb{Z}\}$ form a single Hamiltonian cycle $0, s, 2s, \dots, (m - 1)s$ of odd length $m$, which partitions explicitly into three matchings: $\{\{2js, (2j+1)s\} : 0 \le j \le (m-3)/2\}$, $\{\{(2j+1)s, (2j+2)s\} : 0 \le j \le (m-3)/2\}$, and $\{\{(m-1)s, 0\}\}$. Across all $\frac{1}{2}\varphi(m)$ cycles, this gives $\frac{3}{2}\varphi(m)$ matchings. $\square$

We are now ready to prove Theorems 2 and 3 together.

### Theorem 2 (Quadratic bound for Wu's reduced Erdős–Turán function $E_2(k)$)
For every finite set $A \subset \mathbb{Z}_{>0}$ with $n = |A| \ge 2$,
$$
n \le 3 \cdot \omega\!\left(\prod_{a \neq b \in A} \frac{a + b}{\gcd(a, b)}\right)^2, \qquad \text{equivalently } E_2(k) \le 3 k^2 \text{ for all } k \ge 1.
$$
For finite $A \subseteq \mathbb{N}$ (allowing $0$), $|A| \le 3 \cdot \omega(\prod_{a \neq b \in A} \frac{a + b}{\gcd(a, b)})^2 + 2$.

### Theorem 3 (Square-root lower bounds for all reduced cyclotomic binary forms)
Let $d \ge 2$ be an integer. For every finite set $A \subset \mathbb{Z}_{>0}$ with $n = |A| \ge 2$, let
$$
S_d^{\mathrm{red}}(A) := \left\{ p \text{ prime} : p \mid \frac{\Phi_d(a, b)}{\gcd(a, b)^{\varphi(d)}} \text{ for some } a \neq b \in A \right\}, \qquad r := |S_d^{\mathrm{red}}(A)|.
$$
Then $r \ge 1$ and:
1. If $d \ge 2$ is **even**, then $n \le 3 \varphi(d) r^2$, i.e., $r \ge \sqrt{\frac{n}{3\varphi(d)}}$.
2. If $d = q \ge 3$ is an **odd prime**, then $n \le 3(q - 1) r^2$, i.e., $r \ge \sqrt{\frac{n}{3(q - 1)}}$.
3. If $d \ge 9$ is **odd composite**, then $n \le \frac{27}{4} \varphi(d) r^2$, i.e., $r \ge \sqrt{\frac{4n}{27\varphi(d)}}$.

*(Remark: Theorem 2 is the $d = 2$ case of Theorem 3(1). For $d = 3$ and $d = 6$, Theorem 3 yields $\omega(\prod_{a \neq b \in A} \frac{a^2 + ab + b^2}{\gcd(a, b)^2}) \ge \sqrt{n/6}$ and $\omega(\prod_{a \neq b \in A} \frac{a^2 - ab + b^2}{\gcd(a, b)^2}) \ge \sqrt{n/6}$. For finite $A \subseteq \mathbb{N}$ allowing $0$, note $\widetilde{\Phi}_d(0, b) = \Phi_d(0, 1) = 1$ contributes no prime factor, so removing $0$ gives $|A| \le C_d r^2 + 2$ uniformly with the same $C_d$.)*

*Proof of Theorems 2 and 3.* Index $A = \{a_i : i \in V\}$ with $|V| = n \ge 2$. By Lemma 4.3, for any $i \neq j$, $\widetilde{\Phi}_d(a_i, a_j) > |a_i - a_j|^{\varphi(d)} / \gcd(a_i, a_j)^{\varphi(d)} \ge 1$, so $\widetilde{\Phi}_d(a_i, a_j) \ge 2$ and hence $r = |S_d^{\mathrm{red}}(A)| \ge 1$. Choose a cutoff $H \ge 1$ such that $v_p(\widetilde{\Phi}_d(a_i, a_j)) \le H$ for all $p \in S_d^{\mathrm{red}}(A)$ and all $i \neq j$.

For each prime $p \in S_d^{\mathrm{red}}(A)$, partition $V$ into valuation strata $V_{p, \alpha} := \{i \in V : v_p(a_i) = \alpha\}$ ($\alpha \ge 0$). According to Lemma 4.2, every prime $p \in S_d^{\mathrm{red}}(A)$ falls into exactly one of four nonempty cases (Case A cannot occur in $S_d^{\mathrm{red}}(A)$):

- **Baseline primes $P_{\mathrm{base}}$ (Case C: $d = p^e \ge 3$):** Put $B^{(p)}_{ij} := \frac{\log p}{\varphi(d)} \mathbf{1}_{v_p(a_i) = v_p(a_j),\, u_p(a_i) \equiv u_p(a_j) \pmod p}$. Clearly $B^{(p)} = \frac{\log p}{\varphi(d)} \sum_{\alpha} \sum_{x \in (\mathbb{Z}/p\mathbb{Z})^\times} \mathbf{1}_{V_{p,\alpha,x}} \mathbf{1}_{V_{p,\alpha,x}}^T \succeq 0$. By (5), $B^{(p)}_{ij} = \frac{1}{\varphi(d)} v_p(\widetilde{\Phi}_d(a_i, a_j))\log p$ for all $i, j \in V$ (including $i = j$). Moreover, if $i \neq j$ and $B^{(p)}_{ij} > 0$, then $v_p(a_i) = v_p(a_j)$ and $p \mid (u_p(a_i) - u_p(a_j))$, so $v_p(|a_i - a_j|/\gcd(a_i, a_j)) \ge 1 \ge \frac{1}{\varphi(d)}$, giving $B^{(p)}_{ij} \le v_p(|a_i - a_j|/\gcd(a_i, a_j))\log p$.

- **Case E ($d = 2, p = 2$, if $2 \in S_2^{\mathrm{red}}(A)$):** Put the level-$1$ baseline $B^{(2)}_{ij} := (\log 2)\mathbf{1}_{v_2(a_i) = v_2(a_j)} \succeq 0$. Set $X_2 := \mathbb{Z}/2\mathbb{Z}$, $G_2 := K_2$ (1 matching, bipartite), and $\chi_2(i) := 0$ if $u_2(a_i) \equiv 1 \pmod 4$, $\chi_2(i) := 1$ if $u_2(a_i) \equiv 3 \pmod 4$. For each stratum $\alpha \ge 0$, each level $2 \le k \le H$, and each negation orbit $\{x, -x\} \subseteq (\mathbb{Z}/2^k\mathbb{Z})^\times$, retain $U := \{i \in V_{2,\alpha} : u_2(a_i) \equiv \pm x \pmod{2^k}\}$ with weight $\log 2$ whenever both fibres are nonempty. Because $k \ge 2$ and $x$ is odd, $x \not\equiv -x \pmod 4$, so $\chi_2$ takes opposite values on the two fibres. Distinct strata are disjoint, and within a fixed stratum reduction modulo $2^{k'}$ ($k' \le k$) commutes with negation, so the family $\mathcal{F}_2$ is laminar. By Lemma 4.2 (Case E), $C^{(2)}_{ij} + B^{(2)}_{ij} = v_2(\widetilde{\Phi}_2(a_i, a_j))\log 2$ for all $i \neq j$, while on the diagonal $C^{(2)}_{ii} = 0$ and $B^{(2)}_{ii} = \log 2 = v_2(2)\log 2$. For $i \neq j$ with $v_2(a_i) = v_2(a_j)$, since $u_2(a_i) \equiv u_2(a_j) \pmod 2$ automatically and same colour inside a retained level-$k$ orbit forces $u_2(a_i) \equiv u_2(a_j) \pmod{2^k}$, we have $R^{(2)}_{ij} + B^{(2)}_{ij} \le v_2(u_2(a_i) - u_2(a_j))\log 2 = v_2(|a_i - a_j|/\gcd(a_i, a_j))\log 2$.

- **Split primes (Case B: $p \equiv 1 \pmod d$):** Fix a generator $\zeta \in \mu_d(\mathbb{Z}_p)$ of order $d$, and let $\bar{\zeta} := \zeta \bmod p \in (\mathbb{Z}/p\mathbb{Z})^\times$. Partition $(\mathbb{Z}/p\mathbb{Z})^\times$ into cosets of $\langle \bar{\zeta} \rangle$ and choose a representative $t$ for each coset; every $u \in (\mathbb{Z}/p\mathbb{Z})^\times$ is uniquely $u \equiv t \bar{\zeta}^c \pmod p$ with $c \in \mathbb{Z}/d\mathbb{Z}$. Define $\chi_p(i) := c$ for $u = u_p(a_i) \bmod p$. Then $\chi_p(\zeta u) = \chi_p(u) + 1 \pmod d$ for every $u \in \mathbb{Z}_p^\times$. Set $X_p := \mathbb{Z}/d\mathbb{Z}$, $G_p := G_d$, and weight $w_p := \frac{\log p}{\varphi(d)}$.
  - *For $d = q \ge 3$ an odd prime (Part 2 of Theorem 3):* $G_q = K_q$. For each $\alpha \ge 0$, $1 \le k \le H$, and each $\mu_q(\mathbb{Z}/p^k\mathbb{Z})$-orbit $\mathcal{O} = \{x, \zeta x, \dots, \zeta^{q-1} x\} \subseteq (\mathbb{Z}/p^k\mathbb{Z})^\times$, retain $U := \{i \in V_{p,\alpha} : u_p(a_i) \bmod p^k \in \mathcal{O}\}$ with weight $w_p = \frac{\log p}{q - 1}$ whenever $U$ intersects at least two distinct fibres of $\mathcal{O}$ (so $|U| \ge 2$). Distinct strata are disjoint, and within a stratum reduction modulo $p^{k'}$ ($k' \le k$) maps $\mu_q$-orbits into $\mu_q$-orbits, so $\mathcal{F}_p$ is laminar. For $i, j \in V_{p,\alpha}$ in the same level-$k$ orbit: $\chi_p(i) \neq \chi_p(j)$ iff $u_p(a_i) \equiv \zeta^s u_p(a_j) \pmod{p^k}$ for some $s \in \{1, \dots, q-1\}$, contributing $\frac{\log p}{q-1}$ to $C^{(p)}_{ij}$; and $\chi_p(i) = \chi_p(j)$ iff $u_p(a_i) \equiv u_p(a_j) \pmod{p^k}$, contributing $(q - 1) \cdot \frac{\log p}{q - 1} = \log p$ to $R^{(p)}_{ij}$.
  - *For all other $d$ (Parts 1 and 3 of Theorem 3):* Partition $E(G_d) = M_1 \sqcup \dots \sqcup M_{k_p}$ via Lemma 4.4 ($k_p = \varphi(d)$ if $d$ is even; $k_p = \frac{3}{2}\varphi(d)$ if $d$ is odd). For each edge $e = \{c_1, c_2\} \in E(G_d)$ (writing $s := c_2 - c_1 \in (\mathbb{Z}/d\mathbb{Z})^\times$), each $\alpha \ge 0$, each $1 \le k \le H$, and each $x \in (\mathbb{Z}/p^k\mathbb{Z})^\times$ with $\chi_p(x) = c_1$, let $F_1 := \{i \in V_{p,\alpha} : u_p(a_i) \equiv x \pmod{p^k}\}$ and $F_2 := \{i \in V_{p,\alpha} : u_p(a_i) \equiv \zeta^s x \pmod{p^k}\}$. Retain $U := F_1 \cup F_2$ in $\mathcal{F}_{p, e}$ with weight $w_p = \frac{\log p}{\varphi(d)}$ iff $F_1 \neq \emptyset$ and $F_2 \neq \emptyset$. Clearly $|U| \ge 2$ and $\chi_p(U) = \{c_1, c_2\}$.
    *Laminarity of $\mathcal{F}_{p, \ell} = \bigsqcup_{e \in M_\ell} \mathcal{F}_{p, e}$:* Suppose $U_1 \in \mathcal{F}_{p, e_1}$ (stratum $\alpha_1$, level $k_1$, base $x_1$) and $U_2 \in \mathcal{F}_{p, e_2}$ (stratum $\alpha_2$, level $k_2$, base $x_2$) intersect, with $k_1 \ge k_2$. Then $\alpha_1 = \alpha_2$. Pick $i \in U_1 \cap U_2$; then $\chi_p(i) \in e_1 \cap e_2$. Because $M_\ell$ is a matching, $e_1 = e_2 = \{c_1, c_2\}$ (so $s_1 = s_2 = s$). Either $\chi_p(i) = c_1$, whence $x_1 \equiv u_p(a_i) \equiv x_2 \pmod{p^{k_2}}$, or $\chi_p(i) = c_2$, whence $\zeta^s x_1 \equiv u_p(a_i) \equiv \zeta^s x_2 \pmod{p^{k_2}}$ and cancelling $\zeta^s \in \mathbb{Z}_p^\times$ again gives $x_1 \equiv x_2 \pmod{p^{k_2}}$. In either case $\zeta^s x_1 \equiv \zeta^s x_2 \pmod{p^{k_2}}$ as well, so every $j \in U_1$ lies in $U_2$, i.e., $U_1 \subseteq U_2$.
    *Sum and difference accounting:* For $i \neq j$ in $V_{p,\alpha}$ at level $k$, if $u_p(a_i) \equiv \zeta^s u_p(a_j) \pmod{p^k}$ for some $s \in (\mathbb{Z}/d\mathbb{Z})^\times$, then $\chi_p(i) - \chi_p(j) \equiv s \pmod d$, so $\{i, j\}$ belongs to a unique edge $e = \{\chi_p(i), \chi_p(j)\} \in E(G_d)$ and a unique retained set $U \in \mathcal{F}_{p, e}$, contributing $\frac{\log p}{\varphi(d)}$ to $C^{(p)}_{ij}$. By (4), $C^{(p)}_{ij} = \frac{1}{\varphi(d)} v_p(\widetilde{\Phi}_d(a_i, a_j))\log p$. On the same-colour side, if $i, j$ share a retained level-$k$ set with $\chi_p(i) = \chi_p(j) = c$, then $u_p(a_i) \equiv u_p(a_j) \pmod{p^k}$, and $c$ is incident to $\varphi(d)$ edges of $G_d$, so at level $k$ they contribute at most $\varphi(d) \cdot \frac{\log p}{\varphi(d)} = \log p$ to $R^{(p)}_{ij}$. Summing over $k$ gives $R^{(p)}_{ij} \le v_p(|a_i - a_j|/\gcd(a_i, a_j))\log p$.

- **Mixed ramified primes (Case D: $d = p^e d'$ with $e \ge 1$, $d' > 1$, $p \equiv 1 \pmod{d'}$):** Perform the exact same construction as Case B at **level $k = 1$ only**, using $m_p := d'$, $X_p := \mathbb{Z}/d'\mathbb{Z}$, $G_p := G_{d'}$, and weight $w_p := \frac{\log p}{\varphi(d)}$. (Note that if $d$ is even, then since $p$ is odd we have $d'$ even, so $G_{d'}$ is bipartite with $k_p = \varphi(d') < \varphi(d)$; if $d$ is odd, then $d' \ge 3$ is odd and $k_p = \frac{3}{2}\varphi(d') < \frac{3}{2}\varphi(d)$.) By (6), $C^{(p)}_{ij} = \frac{1}{\varphi(d)} v_p(\widetilde{\Phi}_d(a_i, a_j))\log p$ for all $i, j \in V$ (including $C^{(p)}_{ii} = 0$). On the same-colour side, each vertex of $G_{d'}$ has degree $\varphi(d')$, so $R^{(p)}_{ij} \le \varphi(d')\frac{\log p}{\varphi(d)}\mathbf{1}_{v_p(a_i)=v_p(a_j),\, u_p(a_i)\equiv u_p(a_j)\pmod p} \le \frac{\log p}{\varphi(p^e)} \mathbf{1}_{p \mid (a_i - a_j)/\gcd(a_i, a_j)} \le v_p(|a_i - a_j|/\gcd(a_i, a_j))\log p$.

Let $P \subseteq S_d^{\mathrm{red}}(A)$ be the set of active non-baseline primes (Cases E, B, D), so $|P| \le r$, and let $B := \sum_{p \in P_{\mathrm{base}}} B^{(p)}$ (plus $B^{(2)}$ if $d = 2$ and $2 \in S_2^{\mathrm{red}}(A)$), so $B$ is PSD. Setting $C := \sum_{p \in P} C^{(p)}$ and $R := \sum_{p \in P} R^{(p)}$:
1. **Exact off-diagonal identity:** For all $i \neq j$,
   $$
   C_{ij} + B_{ij} = \frac{1}{\varphi(d)} \log \widetilde{\Phi}_d(a_i, a_j) = \frac{1}{\varphi(d)} \log \Phi_d(a_i, a_j) - \log \gcd(a_i, a_j). \tag{7}
   $$
2. **Diagonal slack:** For all $i \in V$, $C_{ii} = 0$ and $\frac{1}{\varphi(d)}\log \widetilde{\Phi}_d(a_i, a_i) = \frac{1}{\varphi(d)}\log\Phi_d(1)$. In Cases B and D, $B_{ii} = 0 \le \frac{1}{\varphi(d)}\log\Phi_d(1)$. If $d = p^e$ ($p \ge 2$), then $\Phi_d(1) = p$, and $B_{ii} = \frac{\log p}{\varphi(d)}$ if $p \in S_d^{\mathrm{red}}(A)$ and $0$ otherwise; thus $D_{ii} := \frac{1}{\varphi(d)}\log\Phi_d(1) - B_{ii} \ge 0$ in all cases. Setting $D := \operatorname{diag}(D_{ii}) \succeq 0$, we obtain the exact matrix identity
   $$
   C = \frac{1}{\varphi(d)} L - G - B - D, \qquad L_{ij} := \log \Phi_d(a_i, a_j). \tag{8}
   $$
   By Corollary 5.1 and Lemma 4.1, $\frac{1}{\varphi(d)} L$ is CND and $G, B, D$ are PSD, so **$C$ is CND**.
3. **Strict separation:** For all $i \neq j$, summing the primewise bounds over all $p \in S_d^{\mathrm{red}}(A)$ (noting that $P$ and $P_{\mathrm{base}}$ are disjoint, while for $d = 2, p = 2$ we bounded $R^{(2)} + B^{(2)}$ together) and applying Lemma 4.3 gives
   $$
   R_{ij} + B_{ij} \le \sum_{p \in S_d^{\mathrm{red}}(A)} v_p\!\left(\frac{|a_i - a_j|}{\gcd(a_i, a_j)}\right)\log p \le \log\frac{|a_i - a_j|}{\gcd(a_i, a_j)} < \frac{1}{\varphi(d)}\log \widetilde{\Phi}_d(a_i, a_j) = C_{ij} + B_{ij}.
   $$
   Cancelling $B_{ij}$ yields **$R_{ij} < C_{ij}$ for all $i \neq j$**. In particular, $P$ cannot be empty (otherwise $C = R = 0$, contradicting $0 < 0$), so $1 \le |P| \le r$.

Applying Theorem 1 on $(V, P)$:
- If $d$ is even, every $G_p$ ($p \in P$) is bipartite and $k_p \le \varphi(d)$, so Theorem 1(1b) gives $n \le 3\varphi(d)|P|^2 \le 3\varphi(d)r^2$.
- If $d = q \ge 3$ is an odd prime, every $p \in P$ lies in Case B with $G_p = K_q$, so Theorem 1(2) gives $n \le 3(q - 1)|P|^2 \le 3(q - 1)r^2$.
- If $d \ge 9$ is odd composite, every $p \in P$ has $m_p \ge 3$ (so $\frac{m_{\min}}{m_{\min} - 1} \le \frac{3}{2}$) and $k_p \le \frac{3}{2}\varphi(d)$, so Theorem 1(1a) gives $n \le 3 \cdot \frac{3}{2}\varphi(d) \cdot \frac{3}{2}|P|^2 = \frac{27}{4}\varphi(d)r^2$. $\square$

### Corollary 3.1 (Reduced geometric / repunit forms)
For every integer $k \ge 2$, let $q$ be the smallest prime factor of $k$. Then for every finite set $A \subset \mathbb{Z}_{>0}$ with $n = |A| \ge 2$,
$$
\omega\!\left(\prod_{a \neq b \in A} \frac{(a^k - b^k)/(a - b)}{\gcd(a, b)^{k - 1}}\right) \ge \sqrt{\frac{n}{3(q - 1)}}.
$$

*Proof.* Since $q \mid k$, the polynomial $\Phi_q(x, y) = \sum_{j=0}^{q-1} x^j y^{q-1-j}$ divides $(x^k - y^k)/(x - y)$ in $\mathbb{Z}[x, y]$, so $\widetilde{\Phi}_q(a, b)$ divides $\frac{(a^k - b^k)/(a - b)}{\gcd(a, b)^{k-1}}$ for all distinct $a, b \in A$. Hence the prime support contains $S_q^{\mathrm{red}}(A)$, and Theorem 3(1)–(2) gives $|S_q^{\mathrm{red}}(A)| \ge \sqrt{n / (3(q - 1))}$. $\square$

---

## 5. General Positive-Definite Symmetric Binary Quadratic Forms (Theorem 4)

We now extend the method beyond cyclotomic forms to every primitive positive-definite symmetric binary quadratic form $F(x, y) := \kappa x^2 + \lambda xy + \kappa y^2$ ($\kappa \ge 1$, $|\lambda| < 2\kappa$, $\gcd(\kappa, \lambda) = 1$). Two new phenomena occur when $\kappa > 1$ or $\lambda \notin \{-\kappa, 0, \kappa\}$:
1. Primes $p \mid \kappa$ contribute to $v_p(\widetilde{F}(a, b))$ even when $v_p(a) \neq v_p(b)$; we absorb their effect into $G^{(p)}$ via Lemma 5.1.
2. For split primes $p \nmid \kappa(4\kappa^2 - \lambda^2)$, the $p$-adic Hensel roots $\alpha, \alpha^{-1} \in \mathbb{Z}_p^\times$ of $\kappa t^2 + \lambda t + \kappa = 0$ generically have **infinite multiplicative order** in $\mathbb{Z}_p^\times$ ($\alpha^{m_p} \not\equiv 1 \pmod{p^2}$). We show that colouring by the level-$1$ cycle $C_{m_p}$ nonetheless preserves laminarity at every prime-power level $p^k$.

### Lemma 5.1 (Valuation-stratum PSD absorption)
Let $p$ be a prime, $e \ge 1$ an integer, and $a_1, \dots, a_n \in \mathbb{Z}_{>0}$ such that all valuations $v_p(a_i)$ lie in a single residue class modulo $2e$. Then for every $z \in \mathbb{R}^n$ with $\sum_{i=1}^n z_i = 0$,
$$
\sum_{i, j=1}^n z_i z_j \!\left(\min(v_p(a_i), v_p(a_j)) - \frac{e}{2}\mathbf{1}_{v_p(a_i) = v_p(a_j)}\right) \ge 0.
$$

*Proof.* Write $v_p(a_i) = r_0 + 2e m_i$ with $r_0 \in \{0, \dots, 2e - 1\}$ and $m_i \in \mathbb{Z}_{\ge 0}$. Since $\sum_i z_i = 0$, the constant $r_0$ drops out of $\min(v_p(a_i), v_p(a_j)) = r_0 + 2e \min(m_i, m_j)$. Let $M := \max_i m_i$, $S_m := \sum_{i : m_i = m} z_i$ ($0 \le m \le M$), and $T_k := \sum_{m=k}^M S_m$ ($0 \le k \le M + 1$, with $T_0 = \sum_i z_i = 0$ and $T_{M+1} = 0$). Then $S_m = T_m - T_{m+1}$ for all $0 \le m \le M$. Using $(T_m - T_{m+1})^2 \le 2T_m^2 + 2T_{m+1}^2$ and $T_0 = T_{M+1} = 0$, we obtain
$$
\sum_{i, j=1}^n z_i z_j \mathbf{1}_{v_p(a_i) = v_p(a_j)}
= \sum_{m=0}^M S_m^2 = T_1^2 + \sum_{m=1}^M (T_m - T_{m+1})^2
\le T_1^2 + \sum_{m=1}^M (2T_m^2 + 2T_{m+1}^2) \le 4 \sum_{k=1}^M T_k^2.
$$
On the other hand, $\sum_{i, j=1}^n z_i z_j \min(m_i, m_j) = \sum_{k=1}^M T_k^2$. Therefore
$$
2e \sum_{k=1}^M T_k^2 - \frac{e}{2}\sum_{m=0}^M S_m^2 \ge 2e \sum_{k=1}^M T_k^2 - 2e \sum_{k=1}^M T_k^2 = 0. \qquad \square
$$

### Theorem 4 (Square-root lower bound for all positive-definite symmetric binary quadratic forms)
Let $\kappa \in \mathbb{Z}_{\ge 1}$ and $\lambda \in \mathbb{Z}$ satisfy $\gcd(\kappa, \lambda) = 1$ and $-2\kappa < \lambda < 2\kappa$, and write $F(x, y) := \kappa x^2 + \lambda xy + \kappa y^2$ and $\widetilde{F}(a, b) := F(a, b)/\gcd(a, b)^2$. Define
$$
M_\kappa := \prod_{p \mid \kappa} \bigl(2 v_p(\kappa)\bigr), \qquad
N_{\kappa, \lambda} := \prod_{\substack{p \mid (4\kappa^2 - \lambda^2) \\ p \nmid \kappa}} \varphi\!\left(p^{v_p(2\kappa + \lambda) + 1}\right)
$$
(empty products equal $1$). Then for every finite set $A \subset \mathbb{Z}_{>0}$ with $n = |A| \ge 2$, letting $r := \omega(\prod_{a \neq b \in A} \widetilde{F}(a, b))$, we have $r \ge 1$ and
$$
n \le \frac{27}{2}\, M_\kappa N_{\kappa, \lambda}\, r^2.
$$

*Proof.* First, for any distinct $a, b \in A$, writing $u = a/\gcd(a, b)$, $v = b/\gcd(a, b)$ gives distinct positive integers $u, v$ (so $|u - v| \ge 1$ and $uv \ge 2$), hence
$$
\widetilde{F}(a, b) = \kappa(u - v)^2 + (2\kappa + \lambda)uv \ge 1 \cdot 1 + 1 \cdot 2 = 3,
$$
so $r \ge 1$.

Let $S_{\kappa} := \{p : p \mid \kappa\}$ and $S_{\mathrm{ram}} := \{p : p \mid (4\kappa^2 - \lambda^2),\ p \nmid \kappa\}$. For each $p \in S_\kappa$ set $e_p := v_p(\kappa) \ge 1$, and for each $p \in S_{\mathrm{ram}}$ set $t_p := v_p(2\kappa + \lambda) \ge 0$ (well-defined since $2\kappa + \lambda \ge 1$). Partition $A$ by the tuple
$$
\Bigl(\bigl(v_p(a) \bmod 2e_p\bigr)_{p \in S_\kappa},\ \bigl(u_p(a) \bmod p^{t_p + 1}\bigr)_{p \in S_{\mathrm{ram}}}\Bigr).
$$
There are at most $M_\kappa N_{\kappa, \lambda}$ tuples, so by the pigeonhole principle some class $A' \subseteq A$ satisfies $|A'| \ge n / (M_\kappa N_{\kappa, \lambda})$. If $|A'| \le 1$, then $n \le M_\kappa N_{\kappa, \lambda} \le \frac{27}{2} M_\kappa N_{\kappa, \lambda} r^2$ (since $r \ge 1$), and we are done. Assume henceforth $n' := |A'| \ge 2$, and index $A' = \{a_i : i \in V\}$.

We determine $v_p(\widetilde{F}(a_i, a_j))$ for all $i, j \in V$ (including $i = j$) across all three prime classes. For a fixed prime $p$ and any $i, j \in V$, abbreviate $u_i := u_p(a_i)$, $u_j := u_p(a_j)$, and $g' := \gcd(u_i, u_j) = \gcd(a_i, a_j) / p^{\min(v_p(a_i), v_p(a_j))}$; since $p \nmid g'$, the coprime factor $(g')^{-2}$ does not affect $p$-adic valuations (i.e., $v_p(\widetilde{F}(a_i, a_j)) = v_p(F(a_i, a_j)/p^{2\min(v_p(a_i), v_p(a_j))})$).

1. **Primes $p \in S_\kappa$ ($p \mid \kappa$, hence $p \nmid \lambda$ since $\gcd(\kappa, \lambda) = 1$):**
   - If $v_p(a_i) = v_p(a_j)$ (including $i = j$), then $(g')^2 \widetilde{F}(a_i, a_j) = F(u_i, u_j) = \kappa u_i^2 + \lambda u_i u_j + \kappa u_j^2 \equiv \lambda u_i u_j \not\equiv 0 \pmod p$, so $v_p(\widetilde{F}(a_i, a_j)) = 0$.
   - If $v_p(a_i) \neq v_p(a_j)$, then by construction $|v_p(a_i) - v_p(a_j)| \ge 2e_p > e_p$. Assuming without loss of generality $v_p(a_i) < v_p(a_j)$ and setting $\delta := v_p(a_j) - v_p(a_i) \ge 2e_p$, we have $(g')^2 \widetilde{F}(a_i, a_j) = \kappa u_i^2 + \lambda p^\delta u_i u_j + \kappa p^{2\delta} u_j^2$. The first term has exact $p$-adic valuation $e_p$, while the second has valuation $\delta \ge 2e_p > e_p$ and the third has valuation $e_p + 2\delta > e_p$. Since $p \nmid g'$, we obtain $v_p(\widetilde{F}(a_i, a_j)) = e_p$.
   Thus for all $i, j \in V$ (including $i = j$),
   $$
   \frac{1}{2} v_p(\widetilde{F}(a_i, a_j))\log p = \frac{e_p \log p}{2}\bigl(1 - \mathbf{1}_{v_p(a_i) = v_p(a_j)}\bigr). \tag{9}
   $$

2. **Primes $p \in S_{\mathrm{ram}}$ ($p \nmid \kappa$, $p \mid (4\kappa^2 - \lambda^2)$, including $p = 2$ when $\kappa$ is odd and $\lambda$ is even):**
   - If $v_p(a_i) \neq v_p(a_j)$, assuming without loss of generality $v_p(a_i) < v_p(a_j)$, we have $(g')^2 \widetilde{F}(a_i, a_j) \equiv \kappa u_i^2 \not\equiv 0 \pmod p$, so $v_p(\widetilde{F}(a_i, a_j)) = 0$.
   - If $v_p(a_i) = v_p(a_j)$ (including $i = j$), then $(g')^2 \widetilde{F}(a_i, a_j) = F(u_i, u_j)$, and by construction $u_i \equiv u_j \pmod{p^{t_p + 1}}$, so write $u_i = u_j + p^{t_p + 1} w$. Then
     $$
     F(u_i, u_j) = (2\kappa + \lambda) u_j^2 + (2\kappa + \lambda) p^{t_p + 1} w u_j + \kappa p^{2t_p + 2} w^2.
     $$
     The first term has exact valuation $t_p = v_p(2\kappa + \lambda)$ (as $p \nmid u_j$), while the second has valuation at least $2t_p + 1 > t_p$ and the third at least $2t_p + 2 > t_p$ (valid for all primes $p \ge 2$, including $p = 2$). Since $p \nmid g'$, we obtain $v_p(\widetilde{F}(a_i, a_j)) = v_p(F(u_i, u_j)) = t_p$.
   Thus for all $i, j \in V$, setting $B^{(p)}_{ij} := \frac{t_p \log p}{2}\mathbf{1}_{v_p(a_i) = v_p(a_j)} \succeq 0$, we have $\frac{1}{2} v_p(\widetilde{F}(a_i, a_j))\log p = B^{(p)}_{ij}$. Moreover, for $i \neq j$ with $v_p(a_i) = v_p(a_j)$, since $p \nmid g'$ we have $v_p(|a_i - a_j|/\gcd(a_i, a_j)) = v_p(|u_i - u_j|/g') = v_p(u_i - u_j) \ge t_p + 1 > \frac{t_p}{2}$, so $B^{(p)}_{ij} \le v_p(|a_i - a_j|/\gcd(a_i, a_j))\log p$.

3. **Good primes $p \notin S_\kappa \cup S_{\mathrm{ram}}$ (i.e., $p \nmid \kappa(4\kappa^2 - \lambda^2)$):**
   First check $p = 2$: if $2 \notin S_\kappa \cup S_{\mathrm{ram}}$, then $\kappa$ and $\lambda$ are both odd, so $(g')^2 \widetilde{F}(a_i, a_j) \equiv 1 + 1 + 1 \equiv 1 \pmod 2$ when $v_2(a_i) = v_2(a_j)$, and $(g')^2 \widetilde{F}(a_i, a_j) \equiv \kappa u^2 \equiv 1 \pmod 2$ when $v_2(a_i) \neq v_2(a_j)$. Hence $v_2(\widetilde{F}(a_i, a_j)) = 0$ always, so every good prime dividing some $\widetilde{F}(a_i, a_j)$ is **odd** ($p \ge 3$).
   Second, on the diagonal $i = j$, $\widetilde{F}(a_i, a_i) = 2\kappa + \lambda$ divides $4\kappa^2 - \lambda^2$, and $\gcd(2\kappa + \lambda, \kappa) = 1$, so every prime divisor of $2\kappa + \lambda$ lies in $S_{\mathrm{ram}}$; hence $v_p(\widetilde{F}(a_i, a_i)) = 0$ for every good prime $p$.
   Third, let $P := \{p \notin S_\kappa \cup S_{\mathrm{ram}} : p \mid \widetilde{F}(a_i, a_j) \text{ for some } i \neq j \in V\}$ be the set of active good primes, so $|P| \le r$. Fix $p \in P$ and let $K_p := \max_{i \neq j} v_p(\widetilde{F}(a_i, a_j))$. Since $p$ is odd and $p \nmid \kappa(4\kappa^2 - \lambda^2)$, the quadratic $\kappa t^2 + \lambda t + \kappa = 0$ has discriminant $\Delta = \lambda^2 - 4\kappa^2 \not\equiv 0 \pmod p$ and must have a root modulo $p$ (because $p \mid \widetilde{F}(a_i, a_j)$ for some $i \neq j$, forcing $v_p(a_i) = v_p(a_j)$ and $\kappa(u_i/u_j)^2 + \lambda(u_i/u_j) + \kappa \equiv 0 \pmod p$). By Hensel's lemma, $\kappa t^2 + \lambda t + \kappa = 0$ has two roots $\alpha, \alpha^{-1} \in \mathbb{Z}_p^\times$ with $\alpha \not\equiv \alpha^{-1} \pmod p$ (since $p \nmid \Delta$). In fact $\alpha \not\equiv \pm 1 \pmod p$ (since $\kappa(\pm 1)^2 + \lambda(\pm 1) + \kappa = 2\kappa \pm \lambda \not\equiv 0 \pmod p$). Therefore the multiplicative order $m_p := \operatorname{ord}_p(\alpha \bmod p)$ satisfies **$m_p \ge 3$**.

   Now colour $V$ by the level-$1$ cosets of $H_p := \langle \alpha \bmod p \rangle \le (\mathbb{Z}/p\mathbb{Z})^\times$: choose one representative for each coset of $H_p$ in $(\mathbb{Z}/p\mathbb{Z})^\times$, so every $u \in (\mathbb{Z}/p\mathbb{Z})^\times$ is uniquely $u \equiv t \alpha^c \pmod p$ with $c \in \mathbb{Z}/m_p\mathbb{Z}$, and set $\chi_p(i) := c$ for $u = u_p(a_i) \bmod p$. Crucially,
   $$
   \chi_p(\alpha u \bmod p) \equiv \chi_p(u \bmod p) + 1 \pmod{m_p} \qquad \text{for every } u \in \mathbb{Z}_p^\times,
   $$
   **regardless of whether $\alpha^{m_p} = 1$ in $\mathbb{Z}_p^\times$**. Let $G_p := C_{m_p}$ be the cycle on $X_p = \mathbb{Z}/m_p\mathbb{Z}$ with edges $\{c, c + 1\}$. Partition $E(C_{m_p})$ into $k_p \le 3$ matchings $M_{p, 1}, \dots, M_{p, k_p}$ ($2$ matchings if $m_p$ is even; $3$ if $m_p$ is odd). For each directed edge $(c, c + 1)$ in $M_{p, \ell}$, each valuation stratum $V_{p, \alpha_0}$, each level $1 \le k \le K_p$, and each $x \in (\mathbb{Z}/p^k\mathbb{Z})^\times$ with $\chi_p(x \bmod p) = c$, let $F_1 := \{i \in V_{p, \alpha_0} : u_p(a_i) \equiv x \pmod{p^k}\}$ and $F_2 := \{i \in V_{p, \alpha_0} : u_p(a_i) \equiv \alpha x \pmod{p^k}\}$, and retain $U := F_1 \cup F_2$ in $\mathcal{F}_{p, \{c, c+1\}}$ with weight $\frac{1}{2}\log p$ iff $F_1, F_2 \neq \emptyset$.

   **Laminarity of $\mathcal{F}_{p, \ell}$ (even for infinite-order $\alpha \in \mathbb{Z}_p^\times$):** Suppose $U_1$ (stratum $\alpha_1$, level $k_1$, base $x_1$, colour pair $\{c_1, c_1 + 1\} \in M_{p, \ell}$) and $U_2$ (stratum $\alpha_2$, level $k_2$, base $x_2$, colour pair $\{c_2, c_2 + 1\} \in M_{p, \ell}$) intersect, with $k_1 \ge k_2$. Then $\alpha_1 = \alpha_2$. Take $i \in U_1 \cap U_2$; then $\chi_p(i) \in \{c_1, c_1 + 1\} \cap \{c_2, c_2 + 1\}$. Because $M_{p, \ell}$ is a matching on $C_{m_p}$ and $m_p \ge 3$, the two undirected edges $\{c_1, c_1 + 1\}$ and $\{c_2, c_2 + 1\}$ must coincide, and since $m_p \ge 3$ a pair $\{c, c+1\}$ uniquely determines its directed orientation $(c, c+1)$ (as $c + 2 \not\equiv c \pmod{m_p}$). Hence $c_1 = c_2$. If $\chi_p(i) = c_1$, then $x_1 \equiv u_p(a_i) \equiv x_2 \pmod{p^{k_2}}$; if $\chi_p(i) = c_1 + 1$, then $\alpha x_1 \equiv u_p(a_i) \equiv \alpha x_2 \pmod{p^{k_2}}$, and cancelling $\alpha \in \mathbb{Z}_p^\times$ again gives $x_1 \equiv x_2 \pmod{p^{k_2}}$. Hence $\alpha x_1 \equiv \alpha x_2 \pmod{p^{k_2}}$ as well, so $U_1 \subseteq U_2$.

   **Sum and difference accounting for $p \in P$:** For $i \neq j$ in $V_{p, \alpha_0}$, $F(u_i, u_j) = \kappa(u_i - \alpha u_j)(u_i - \alpha^{-1} u_j)$ in $\mathbb{Z}_p$. Since $\alpha \not\equiv \alpha^{-1} \pmod p$, at most one factor is divisible by $p$, so $v_p(F(u_i, u_j)) = \sum_{k=1}^{K_p} \mathbf{1}_{u_i \equiv \alpha u_j \text{ or } u_j \equiv \alpha u_i \pmod{p^k}}$. Moreover $u_i \equiv \alpha u_j$ and $u_j \equiv \alpha u_i$ cannot both hold mod $p$ since $\alpha^2 \not\equiv 1 \pmod p$. Thus each level $k$ contributes $\frac{1}{2}\log p$ to $C^{(p)}_{ij}$ from a unique edge of $C_{m_p}$, yielding $C^{(p)}_{ij} = \frac{1}{2} v_p(\widetilde{F}(a_i, a_j))\log p$ for all $i, j \in V$ (including $C^{(p)}_{ii} = 0$). On the same-colour side, each colour $c \in \mathbb{Z}/m_p\mathbb{Z}$ lies in exactly $2$ edges of $C_{m_p}$, so each level $k$ with $u_i \equiv u_j \pmod{p^k}$ contributes at most $2 \cdot \frac{1}{2}\log p = \log p$ to $R^{(p)}_{ij}$, giving $R^{(p)}_{ij} \le v_p(|a_i - a_j|/\gcd(a_i, a_j))\log p$.

**Assembly of $C$, CND, and strict separation.** Let $B := \sum_{p \in S_{\mathrm{ram}}} B^{(p)} \succeq 0$, $C := \sum_{p \in P} C^{(p)}$, $R := \sum_{p \in P} R^{(p)}$, and $L_{ij} := \log F(a_i, a_j)$. Summing the three prime classes over ALL primes $p$ gives the exact identity for all $i, j \in V$ (both $i \neq j$ and $i = j$):
$$
\frac{1}{2} L_{ij} - G_{ij} = \frac{1}{2}\log \widetilde{F}(a_i, a_j)
= \frac{1}{2}\log\kappa - \sum_{p \in S_\kappa} \frac{e_p \log p}{2}\mathbf{1}_{v_p(a_i) = v_p(a_j)} + B_{ij} + C_{ij}.
$$
Rearranging yields
$$
C_{ij} = \frac{1}{2} L_{ij} - \frac{1}{2}\log\kappa - \sum_{p \notin S_\kappa} G^{(p)}_{ij} - \sum_{p \in S_\kappa}\!\left(G^{(p)}_{ij} - \frac{e_p \log p}{2}\mathbf{1}_{v_p(a_i) = v_p(a_j)}\right) - B_{ij}. \tag{10}
$$
For any $z \in \mathbb{R}^V$ with $\sum_{i \in V} z_i = 0$:
- $\frac{1}{2} q_L(z) \le 0$ by Theorem 5 (since $F(x, y) = \kappa(x^2 + \frac{\lambda}{\kappa} xy + y^2)$ with $\frac{\lambda}{\kappa} \in (-2, 2)$);
- the constant $-\frac{1}{2}\log\kappa$ contributes $0$;
- $-q_{G^{(p)}}(z) \le 0$ for every $p \notin S_\kappa$ (Lemma 4.1);
- $-q_{G^{(p)} - \frac{e_p\log p}{2}\mathbf{1}_{v_p = v_p}}(z) \le 0$ for every $p \in S_\kappa$ (Lemma 5.1, since all $v_p(a_i)$ on $A'$ are congruent modulo $2e_p$);
- $-q_B(z) \le 0$ (as $B \succeq 0$).
Hence **$C$ is CND**.

For strict separation, take any distinct $i, j \in V$. Since $P$ and $S_{\mathrm{ram}}$ are disjoint,
$$
R_{ij} + B_{ij} \le \sum_{p \in P \cup S_{\mathrm{ram}}} v_p\!\left(\frac{|a_i - a_j|}{\gcd(a_i, a_j)}\right)\log p \le \log\frac{|a_i - a_j|}{\gcd(a_i, a_j)}.
$$
On the other hand, since $\sum_{p \in S_\kappa} \frac{e_p \log p}{2}\mathbf{1}_{v_p(a_i) \neq v_p(a_j)} \le \frac{1}{2}\log\kappa$ and $\frac{\lambda}{\kappa} > -2$,
$$
C_{ij} + B_{ij} = \frac{1}{2}\log\frac{\kappa a_i^2 + \lambda a_i a_j + \kappa a_j^2}{\gcd(a_i, a_j)^2} - \sum_{p \in S_\kappa}\frac{e_p\log p}{2}\mathbf{1}_{v_p(a_i) \neq v_p(a_j)}
\ge \frac{1}{2}\log\frac{a_i^2 + (\lambda/\kappa)a_i a_j + a_j^2}{\gcd(a_i, a_j)^2}
> \log\frac{|a_i - a_j|}{\gcd(a_i, a_j)}.
$$
Cancelling $B_{ij}$ gives **$R_{ij} < C_{ij}$ for all $i \neq j$**. In particular, $P \neq \emptyset$ (otherwise $C = R = 0$, impossible), so $1 \le |P| \le r$.

Finally, every $p \in P$ has $k_p \le 3$ and $m_p \ge 3$ (so $\frac{m_{\min}}{m_{\min} - 1} \le \frac{3}{2}$). Applying Theorem 1(1a) on $(V, P)$ gives
$$
n' \le 3 \cdot 3 \cdot \frac{3}{2} |P|^2 = \frac{27}{2} |P|^2 \le \frac{27}{2} r^2,
$$
and therefore $n \le M_\kappa N_{\kappa, \lambda} n' \le \frac{27}{2} M_\kappa N_{\kappa, \lambda} r^2$. $\square$

---

## 6. Computational Verification and Limits

**What is proved by hand vs. checked by computation.** Every theorem, lemma, and corollary in Sections 2–5 is proved completely by hand for all $n \ge 2$. No step of any proof relies on computer search. Two independent Python 3 standard-library scripts (`verify_primary.py` and `verify_independent.py`, executed by `run_all.sh` in under 5 seconds) cross-check all algebraic identities, laminar constructions, spectral budgets, Hall matchings, CND/PSD properties, and negative controls on concrete instances:
- `verify_primary.py` constructs the full laminar families, computes exact two-copy Hall matchings via augmenting paths, verifies the CND geometry weights $h_i$, verifies Step 1 and Step 2 budgets, tests Wu's and Jun4M's $E_2$ witness sets, tests $\Phi_d$ for $d \in \{2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 18, 21\}$ (including Füredi–Gyarmati's Table 1 sets for $d = 3$), tests 15 quadratic forms $\kappa x^2 + \lambda xy + \kappa y^2$ (confirming infinite-order Hensel roots for $(2, -1)$, $(3, 2)$, $(3, -2)$), verifies the Laplace–Hadamard series and explicit positive witnesses for $c \in \{2.5, 3.0, 4.0, 5.0\}$, and checks negative controls (step-$1$ failure of Lemma 5.1, anomalous $v_2$ jump of $11x^2 - 6xy + 11y^2$, rejection of crossing families).
- `verify_independent.py` uses independent algorithms: exact integer Möbius inversion for $\Phi_d(a, b)$, exhaustive divisibility audit of Lemma 4.2 across 819 coprime pairs and all primes $p \le 61$, 50-digit `Decimal` pivoted LDL$^T$ verification of CND for $c \in [-1.999, 2]$ and failure at $c = 2.25$ and $c = 3.0$, numerical verification of the Fourier transform identity $\widehat{f}(\xi) = \pi\xi/\sinh(\pi\xi)$, term-by-term complex character-averaging verification on the $K_3$ Laplacian for $d = 3$, and independent negative controls.

**Limits and open questions.**
1. Our results do **not** improve the exponent $1/2$ in Erdős Problem #126 ($f(n) \gg \sqrt{n}$), nor do they settle Erdős's upper-bound question $f(n) = o(n/\log n)$, nor Füredi's exact small-value conjecture $E_1(3) = 5$ ($f(6) = 4$) or Wu's Problem 1 ($E_1(k) = E_2(k)$ for all $k \ge 2$).
2. By Theorem 5, the logarithmic quadratic kernel $L_c(x, y) = \log(x^2 + cxy + y^2)$ ceases to be CND for $c > 2$, so extending square-root bounds to indefinite/hyperbolic symmetric quadratic forms $\kappa x^2 + \lambda xy + \kappa y^2$ with $\lambda > 2\kappa$, or to genuinely asymmetric binary forms $a + \rho b$ in $\mathbb{Z}[\omega]$ (Theorem 1 of Füredi–Gyarmati 2026, since $\log|z_i + z_j|$ fails CND in $\mathbb{C}$), requires a different analytic kernel.
3. For odd composite $d \ge 9$ in Theorem 3(3), replacing the elementary 3-matching cycle decomposition ($k_p \le \frac{3}{2}\varphi(d)$) by Vizing's theorem ($k_p \le \varphi(d) + 1$) would sharpen the constant $\frac{27}{4}\varphi(d)$ to $\frac{9}{2}(\varphi(d) + 1)$, without changing the $\sqrt{n}$ growth rate.

---

## 7. References

- T. Adamczewski (repository maintainer), *Erdős problem #126: proof* (Lean 4 formalization by GPT-6 Astra), `https://github.com/tadamcz/erdos126` (2026).
- T. Adamczewski and T. F. Bloom, *FrontierMath Erdős*, `https://arxiv.org/abs/2609.25050` (2026).
- S. Bao, *An elementary quantitative proof of Erdős Problem 126*, Intelligence, Mathematics and Society 1(1), article 3, `https://doi.org/10.5281/zenodo.24461439` (2026).
- P. Erdős and P. Turán, *On a problem in the elementary theory of numbers*, Amer. Math. Monthly 41 (1934), 608–611.
- E. Füredi and K. Gyarmati, *Erdős–Turán Theorem and Eulerian Integers*, `https://arxiv.org/abs/2602.07545` (2026).
- J. Lee (`Jun4M`), *Search code and computed values for $E_1(k)$ and $E_2(k)$, Erdős Problem #126*, `https://github.com/Jun4M/erdos126`, `https://doi.org/10.5281/zenodo.21991689` (2026).
- B.-L. Wu, *Sumsets with restricted number of prime factors*, Lithuanian Mathematical Journal 59(2) (2019), 251–260.
