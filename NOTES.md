# Research Notes and Prior-Art Log — Erdős Problem #126

## 1. Initial Status and Existing Submissions (Section 1 Checks)

- `python3 ops/mm.py 126`:
  `126 | open for partials | counted partials: 1 | set aside: 0`
- `python3 ops/status.py 126`:
  `126 | status: solved | claim: proved | updated 2026-10-08 | claims 2: 2026_09_03_adamczewski, 2026_09_04_johnvictor36`
- `COUNTED.md` / `python3 -I ops/rev.py sl741x`:
  One verified partial (`sl741x`, 2026-12-26, David Balsa, `davidbp87-droid/erdos-126-prime-support-constructions`): explicit finite lower-bound witness sets showing $E_1(s) \ge 14, 15, 17, 20, 21, 23, 26, 28, 31, 32$ for $s = 8..17$. No theorems.
- `erdosproblemaday.com/problem/126` and `erdosproblemaday.com/day/126-pairwise-sum-smooth`:
  July 2026 site write-up reducing Problem #126 to uniform binary $S$-unit bounds and showing local prime-by-prime halving stops at $2^s$ via CRT; notes the September 2026 Lean resolution.
- `erdosproblemaday.com/report/126`: `Not found`.
- `FormalConjectures/ErdosProblems/126.lean`:
  - `erdos_126` ($f(n)/\log n \to \infty$): `research solved`, Lean proof at `tadamcz/erdos126`.
  - `erdos_126.variants.IsBigO` ($\log n \ll f(n) \ll n/\log n$): `research solved`.
  - `erdos_126.variants.isLittleO` ($f(n) = o(n/\log n)$): `research open`.

## 2. Prior-Art Searches (Sections 1 & 4)

### 2.1 Initial searches
- `python3 ops/ghtree.py 126`:
  - `grandchallenge/MATH-PROGRAMME`: `governance/erdos_compendium/editorial/0126.md` (literature summary of `tadamcz/erdos126`).
  - `plasma-ai/erdos`: 5 files under `library/arithmetic_functions/adamczewski_2026_erdos126/` + wiki pages `E0126/` documenting the GPT-6 Astra two-copy laminar-kernel proof ($|A| \le 3|S(A)|^2$ for positive $A$, $|A| \le 3|S(A)|^2 + 2$ for $A \subseteq \mathbb{N}$) and the `JohnVictor36/Erdos_126_lean` proof ($f(n) \ge \sqrt{n/12}$).
  - `lefttosolve2/open-math-agents`: 7 proofs + 9 reductions on `erdos_126.variants.isLittleO` (only elementary bridges/reductions `H1`; the core `H2` remains unproved).
  - `rjwalters/lean-genius`: metadata/statement files for 126.
- `sh ops/ghprior.sh 126`:
  - Repos: `davidbp87-droid/erdos-126-prime-support-constructions`, `tadamcz/erdos126`, `znhjsnb/palomar-erdos-126`, `vibemathing/problem-erdosproblems-126`, `vibemathing/problem-um-ep-126-erd-s-problem-126-8c64aafb`, `JohnVictor36/Erdos_126_lean`, `Jun4M/erdos126`.
  - Checked all branches of `tadamcz/erdos126` (main + dependabot), `JohnVictor36/Erdos_126_lean` (main), `Jun4M/erdos126` (main), `davidbp87-droid/erdos-126-prime-support-constructions` (master).
  - Read `Jun4M/erdos126/README.md`: computational search for Wu's $E_1(k)$ ($k \le 17$) and $E_2(k)$ ($k \le 11$), divisor-set collapse lemma, discussion of Wu (2019) Problems 1–4 and Füredi's 2024 BSc thesis conjecture $f(6) = 4$ ($E_1(3) = 5$).
- `python3 -I ops/ztitle.py 126`:
  - `10.5281/zenodo.24461438` / `24461439`: S. Bao, *An elementary quantitative proof of Erdős Problem 126* (2026-11-23). Downloaded and read all 15 pages: exposition of GPT-6 Astra's signed laminar-kernel proof of $|A| \le 3|S(A)|^2$ (and notes a companion manuscript [4] refining the abstract constant $3$ to $5/2$ via fractional matching). Does **not** treat $E_2(k)$, cyclotomic forms $\Phi_d$, or general quadratic forms.
  - `10.5281/zenodo.21991689`..`22150288`: J. Lee (`Jun4M`), search code for $E_1(k)$ and $E_2(k)$.
- `python3 -I ops/prior.py 'Erdős Problem 126' 'distinct prime factors a+b'`:
  Found Bao (Zenodo 24461438/24461439) and unrelated records.
- `python3 -I ops/hexagrep.py '\b126\b' 'pairwise sums|a \+ b.*prime'`: 0 matches.
- `grep -i -E '(126|pairwise sum|prime factor.*a\+b)' ops/nistal.txt`: 0 matches.
- Web search + `ops/axget.py`:
  - Located E. Füredi and K. Gyarmati, *Erdős–Turán Theorem and Eulerian Integers*, `arXiv:2602.07545` (Feb 2026). Downloaded PDF via `ops/axget.py` and read pages 1–6 and 12–16: proves only logarithmic bounds $\omega(\prod_{a \neq b \in A} (a^2 - ab + b^2)) > \frac{\log |A| - \log 38}{2\log 3}$ and $\omega(\prod_{a \neq b \in A} (a^2 + ab + b^2)) > \frac{\log |A| - \log 146}{2\log 3}$, plus $\gg \log |A|$ for $a + \rho b$ in $\mathbb{Z}[\omega]$ and Theorem 3 for certain positive-coefficient polynomials.
  - Downloaded `arXiv:2609.25050` abstract (Adamczewski–Bloom, *FrontierMath Erdős*, Sep 2026): documents GPT-6 Astra's resolution of Problem #126.

### 2.2 Section 4 targeted prior-art searches (after theorems were established)
- `sh ops/ghname.sh 'laminar cyclotomic' 'Furedi Gyarmati' 'Wu E2 Erdos' 'a^2+ab+b^2 prime' 'gcd pairwise sums' 'Erdos 126 gcd'`:
  0 relevant hits (only 1 unrelated repo `TiagoCavalcante/freshmans_nightmare` about primes $1 \bmod 3$).
- `python3 -I ops/hexagrep.py 'cyclotomic.*prime' 'a\^2 \+ ab \+ b\^2|E_2\(k\)|E2\(k\)'`: 0 matches.
- `grep -i -E '(cyclotomic|furedi|gyarmati|e_2|pairwise)' ops/nistal.txt`: 2 unrelated graph-theory/geometry entries.
- GitHub issues searches (`gh api -X GET search/issues`):
  - `q='Erdos 126'`: `google-deepmind/formal-conjectures#9965` (port of `tadamcz/erdos126`), `We-Solve/research#1204` (inspected in full: literature report reading the 3-page PDF of the original $a + b$ proof and testing 40 random sets — no generalizations), `tadamcz/erdos1#9`, `tharunekam/math-work#37`.
  - `q='repo:1337isnot1337/solved-conjectures 126'`: no issue on Erdős #126 (issue #126 is Carmichael's conjecture).
  - `q='Furedi Gyarmati'`: 0 relevant hits.
- `python3 -I ops/dcs.py`:
  - `titles.title:"Signed laminar"`: 0 results.
  - `descriptions.description:"Erdos" AND descriptions.description:"cyclotomic"` (23 results), `descriptions.description:"pairwise sums" AND descriptions.description:"prime factors"` (8 results), `titles.title:"Erdos" AND titles.title:"126"` (5 results): none overlap with $E_2(k) \le 3k^2$, cyclotomic $\Phi_d$ square-root bounds, or quadratic forms $\kappa x^2 + \lambda xy + \kappa y^2$.
- Web searches for `"a^2 + ab + b^2" OR "a^2 - ab + b^2" "distinct prime" "sqrt" OR "n^{1/2}" OR "laminar"`, `"cyclotomic" "distinct prime factors" "Phi_d"`, `"Erdős Problem 126" 2026 "E_2" OR "reduced" OR "cyclotomic"`: 0 matching prior works.

## 3. Failed Attempts, Course Corrections, and Doubts

1. **Attempted $f(n) = o(n/\log n)$ via Turán on smooth-sum graph / residue-class LPs / large prime gaps:**
   - Turán's theorem on the non-$y$-smooth graph on $[1, N]$ gives average degree $\asymp N \frac{\log(2K)}{\log N}$, so $\alpha \gg \frac{\log N}{\log(2K)}$, far short of $N$.
   - Partitioning into residue classes modulo smooth $M$ yields the constraint $x_r + x_{r'} \le \gcd(r + r', M)/M$, which failed to beat density $1/2$ (matching $\{1, \dots, \lfloor(p_{s+1}-1)/2\rfloor\}$).
   - Exploiting a large prime gap $[p_{s+1}, p_{s+2})$ inside $[1, (p_{s+2}-1)/2]$ still forbids $a + b = p_{s+1}$, pairing elements across $p_{s+1}/2$ and yielding zero net gain over $(p_{s+1}-1)/2$.
2. **Attempted exponent improvement ($n = o(r^2)$) inside the abstract signed laminar-kernel framework:**
   - On $A = \{1, \dots, n\}$ ($r \asymp n/\log n$), $\Sigma \asymp n^2\log n$ and $T \asymp n^2$, so Step 2 ($nT \le 3r\Sigma$) is tight up to a constant, whereas Step 1 ($\Sigma \le rT$) loses a factor of $\asymp n/(\log n)^2$.
   - However, in the abstract framework, the matrix $Q = I_n - \frac{1}{n}\mathbf{1}\mathbf{1}^T$ tested against Hadamard vectors attains $\sum_{p=1}^r \sigma_p^T Q \sigma_p = r n \approx r T$, and rank vs. covering bounds for $r$ partitions into $B$ blocks of size $s$ both meet at $B = s = r$, $n = r^2$. Furthermore, Bao (2026) cites an unpublished companion manuscript [4] studying sharpness and constant optimization in the abstract signed laminar framework, so we avoided making our main claim about constant/sharpness tweaks of Theorem 2.1.
3. **Attempted complex-plane extension ($a + b$ in $\mathbb{Z}[\omega]$ or $\mathbb{Z}[i]$, Füredi–Gyarmati Theorem 1):**
   - Tested whether $\log|z_i + z_j|$ is CND on a narrow sector $|\arg(z)| < \varepsilon$: **false** for every $\varepsilon > 0$! Taking $z_1 = 1 + i\delta$, $z_2 = 1 - i\delta$ and $z = (1, -1)$ gives $\log|2z_1| + \log|2z_2| - 2\log|z_1 + z_2| = \log(1 + \delta^2) > 0$. So the complex-plane logarithmic sum kernel is not CND on any 2D sector.
4. **Subtle bug caught and fixed in Theorem 4 (general $\kappa x^2 + \lambda xy + \kappa y^2$):**
   - Initially tried treating ramified primes $p \mid (4\kappa^2 - \lambda^2)$ directly via $p$-adic root orbits without pigeonholing. Testing $11x^2 - 6xy + 11y^2$ at $p = 2$ revealed an anomalous jump from $v_2(F(1, 9)) = 4$ to $v_2(F(1, 5)) = 8$, which would have exceeded the difference valuation $v_2(9 - 1) = 3$ by $0.5\log 2$.
   - Fixing this via congruence pigeonholing $u_p(a) \bmod p^{v_p(2\kappa+\lambda)+1}$ eliminated all ramified primes uniformly in 5 lines (making $v_p(\widetilde{F}(a_i, a_j)) = v_p(2\kappa+\lambda)$ exact on every valuation stratum).
   - Also caught that for $p \mid \kappa$, valuation-stratum absorption $G^{(p)} - \frac{e_p\log p}{2}\mathbf{1}_{v_p = v_p} \succeq 0$ on $\mathbf{1}^\perp$ fails at step $1$ (counterexample $v = (0, 1, 2)$, $z = (1, -2, 1)$ gives $-1 < 0$), and holds cleanly at step $2e_p$. Both phenomena are explicitly included as negative controls in our verification scripts.
5. **Subtle bug caught and fixed in $d = 6$ ($a^2 - ab + b^2$):**
   - Initially considered using a single 6-orbit family for $d = 6$, which fails Step 2 because the two-copy matching can match $i$ to $h(i)$ across non-adjacent fibres (colour difference $2, 3, 4 \pmod 6$) where $Q_p(i, h(i)) = 0$. Replacing 6-orbits by edge-matching-decomposed 2-fibre sets ($2$ matchings of $C_6$, both oriented by $(-1)^{\chi_p}$) fixed this completely and yielded $n \le 6r^2$.

## 4. Open Doubts / Possible Future Refinements

- For odd composite $d \ge 9$, Vizing's theorem immediately improves the constant $\frac{27}{4}\varphi(d)$ to $\frac{9}{2}(\varphi(d)+1)$, and for prime powers $d = q^e$ ($e \ge 2$) the uniform-$m$ case of Theorem 1(1b) gives $\frac{9}{2}\varphi(d)$ (or $3(\varphi(d)+1)$ with Vizing). We kept the completely self-contained bound $\frac{27}{4}\varphi(d)$ in Theorem 3(3) to avoid external graph-colouring citations.
- Exact constant in Lemma 5.1: $\sum_{m=0}^M (T_m - T_{m+1})^2 / \sum_{k=1}^M T_k^2$ is strictly bounded by $4\cos^2(\frac{\pi}{2M+2}) < 4$ (approaching $4$ as $M \to \infty$), so the modulus $2e_p$ in Lemma 5.1 is essentially sharp for the quadratic-form absorption inequality.
- None of the proofs has been checked by a human mathematician yet.
