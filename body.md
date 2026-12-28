**Status note:** The printed question of Erdős Problem #126 ($f(n)/\log n \to \infty$) was already answered in the affirmative by others in September 2026 ($f(n) \gg \sqrt{n}$). This note proves new all-$n$ square-root lower bounds for three direct extensions in the #126 literature: Wu's reduced function $E_2(k)$, all reduced cyclotomic forms $\Phi_d(a, b)/\gcd(a, b)^{\varphi(d)}$ (including Füredi–Gyarmati's $a^2 \pm ab + b^2$), and all reduced positive-definite symmetric binary quadratic forms, plus the exact CND boundary for quadratic logarithmic kernels.

## Statement

Erdős Problem #126 asks whether $f(n)/\log n \to \infty$, where $f(n) = \min_{|A|=n,\, A \subseteq \mathbb{N}} \omega(\prod_{a \neq b \in A} (a + b))$. Wu (2019) defines $E_2(k) = \max\{|A| : A \subset \mathbb{Z}_{>0},\, \omega(\prod_{a \neq b \in A} \frac{a + b}{\gcd(a, b)}) \le k\}$, and Füredi–Gyarmati (2026, arXiv:2602.07545) study $\omega(\prod_{a \neq b \in A} f(a, b))$ for $a^2 \pm ab + b^2$ and higher-degree forms. We study $\omega(\prod_{a \neq b \in A} \widetilde{\Phi}_d(a, b))$ for $\widetilde{\Phi}_d(a, b) := \Phi_d(a, b)/\gcd(a, b)^{\varphi(d)}$ ($d \ge 2$) and $\omega(\prod_{a \neq b \in A} \widetilde{F}(a, b))$ for $\widetilde{F}(a, b) := (\kappa a^2 + \lambda ab + \kappa b^2)/\gcd(a, b)^2$ ($\kappa \ge 1$, $|\lambda| < 2\kappa$, $\gcd(\kappa, \lambda) = 1$).

## Known

- Erdős–Turán (1934) proved $\log n \ll f(n) \ll n/\log n$.
- In September 2026, GPT-6 Astra (`tadamcz/erdos126`, Adamczewski–Bloom arXiv:2609.25050, Bao Zenodo 24461439) and `JohnVictor36/Erdos_126_lean` proved $|A| \le 3|S(A)|^2$ for positive $A$ ($|A| \ge 2$), giving $f(n) \ge \sqrt{(n-2)/3}$.
- Wu (2019) proved $E_1(k) \le E_2(k) \le 2^k$; no subexponential bound on $E_2(k)$ was known.
- Füredi–Gyarmati (2026, Corollaries 1–2) proved $\omega(\prod_{a \neq b \in A} (a^2 \pm ab + b^2)) \gg \log |A|$.
- The upper bound $f(n) = o(n/\log n)$, the true exponent of $f(n)$, and exact values like $E_1(3) = 5$ remain open.

## Result

All five theorems below are proved by hand for all $n \ge 2$:

1. **Theorem 1 (Graph-Coloured Laminar Kernel Theorem).** Extends the 2-sign laminar-kernel estimate to colour-graphs $G_p = (X_p, E_p)$ ($|X_p| = m_p \ge 2$) split into $\le K$ matchings with laminar families per matching: $n \le 3K\frac{m_{\min}}{m_{\min}-1}r^2$ in general, $n \le 3K r^2$ if every $G_p$ is bipartite or $m_p$ is constant, and $n \le 3(q-1)r^2$ for a single laminar family with $G_p = K_q$.
2. **Theorem 2 (Wu's $E_2(k)$).** For every finite $A \subset \mathbb{Z}_{>0}$ ($n \ge 2$), $\omega(\prod_{a \neq b \in A} \frac{a+b}{\gcd(a,b)}) \ge \sqrt{n/3}$, i.e., $E_2(k) \le 3k^2$ for all $k \ge 1$ ($|A| \le 3r^2 + 2$ for $A \subseteq \mathbb{N}$), improving Wu's $2^k$ to quadratic.
3. **Theorem 3 (Reduced Cyclotomic Forms).** For every $d \ge 2$ and finite $A \subset \mathbb{Z}_{>0}$ ($n \ge 2$), with $r = \omega(\prod_{a \neq b \in A} \widetilde{\Phi}_d(a, b))$: $n \le 3\varphi(d)r^2$ (even $d \ge 2$); $n \le 3(q - 1)r^2$ (odd prime $d = q \ge 3$); $n \le \frac{27}{4}\varphi(d)r^2$ (odd composite $d \ge 9$). For $a^2 + ab + b^2$ ($d = 3$) and $a^2 - ab + b^2$ ($d = 6$), $\omega^{\mathrm{red}} \ge \sqrt{n/6}$, upgrading Füredi–Gyarmati (2026) from $\log n$ to $\sqrt{n}$. **Corollary 3.1:** for all $k \ge 2$ with smallest prime factor $q$, $\omega(\prod_{a \neq b \in A} \frac{(a^k - b^k)/(a - b)}{\gcd(a, b)^{k-1}}) \ge \sqrt{n/(3(q - 1))}$.
4. **Theorem 4 (Symmetric Positive-Definite Quadratic Forms).** For $\kappa \ge 1$, $|\lambda| < 2\kappa$, $\gcd(\kappa, \lambda) = 1$, and finite $A \subset \mathbb{Z}_{>0}$ ($n \ge 2$), $n \le \frac{27}{2} M_\kappa N_{\kappa,\lambda}\, \omega(\prod_{a \neq b \in A} \widetilde{F}(a, b))^2$, where $M_\kappa = \prod_{p \mid \kappa} (2 v_p(\kappa))$ and $N_{\kappa,\lambda} = \prod_{p \mid (4\kappa^2 - \lambda^2),\, p \nmid \kappa} \varphi(p^{v_p(2\kappa+\lambda)+1})$.
5. **Theorem 5 (Sharp CND Threshold).** For real $c > -2$, $\log(x^2 + cxy + y^2)$ is CND on $(0, \infty)$ iff $c \in (-2, 2]$.

## Method

- **Combinatorial:** Complex character averaging over $\mathbb{Z}/m_p\mathbb{Z}$ handles arbitrary colour-graphs in Step 1, combined with matching-decomposed laminar families (or single $K_q$ families) in the two-copy Hall matching and CND geometry step.
- **Analytic:** For $c \in (-2, 2]$, $\log(x^2 + cxy + y^2) = 2\log(x+y) - \sum_{m \ge 1} \frac{(2-c)^m}{m}\frac{(xy)^m}{(x+y)^{2m}}$ has PSD Hadamard powers via the Gamma integral. For $c = 2\cosh\beta > 2$, $\widehat{g_c''}(\xi) = 2\pi\xi\cos(\beta\xi)/\sinh(\pi\xi)$ is negative at $\xi_0 = \pi/\beta$, giving explicit positive zero-sum quadratic forms.
- **Arithmetic:** Subtracting the PSD kernel $\log\gcd(a_i, a_j)$ stratifies each prime by $v_p(a_i)$. For $\Phi_d$, all split, inert, prime-power, and mixed ramified primes are classified exactly. For $\kappa x^2 + \lambda xy + \kappa y^2$, primes $p \mid \kappa$ are absorbed into $G^{(p)}$ via a $2v_p(\kappa)$-residue PSD inequality, ramified primes are frozen mod $p^{v_p(2\kappa+\lambda)+1}$, and infinite-order Hensel roots retain laminarity via level-1 $C_{m_p}$ matchings.

## How to check

Run `sh run_all.sh` (pure Python 3 stdlib, ~4.5 s). `verify_primary.py` and `verify_independent.py` independently check all identities, laminarity, Hall matchings, 50-digit `Decimal` CND/PSD, Möbius-inversion valuation audits, and positive/negative controls.

## What is not ours

The #126 resolution ($f(n) \gg \sqrt{n}$), two-copy matching lemma, and CND geometry lemma are due to GPT-6 Astra / Adamczewski (`tadamcz/erdos126`) and Bao (2026). The function $E_2(k)$ is due to Wu (2019); the Eulerian forms are due to Füredi–Gyarmati (2026).

## Status

Partial result / generalizations on a solved prize problem: Theorems 1–5 are proved by hand for all $n \ge 2$ and cross-checked in Python; not reviewed by a human mathematician.
