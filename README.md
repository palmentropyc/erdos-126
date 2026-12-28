# Erdős Problem #126 — Reduced, Cyclotomic, and Quadratic Square-Root Prime-Support Bounds

The printed question of Erdős Problem #126 (whether $f(n)/\log n \to \infty$) was answered in the affirmative by others in September 2026 ($f(n) \gg \sqrt{n}$). This repository gives self-contained, all-$n$ hand-proved square-root prime-support lower bounds for three direct generalizations in the Problem #126 literature:

- **Theorem 1 (Graph-Coloured Laminar Kernel Theorem):** generalizes the signed laminar-kernel bound to arbitrary colour-graphs and complete-graph $K_q$ orbit families via complex character averaging.
- **Theorem 2 (Wu's reduced function $E_2(k)$):** proves $E_2(k) \le 3k^2$ for all $k \ge 1$, improving Wu (2019)'s exponential bound $2^k$ to quadratic.
- **Theorem 3 (Reduced cyclotomic binary forms $\Phi_d(a, b)/\gcd(a, b)^{\varphi(d)}$):** proves $\omega^{\mathrm{red}} \gg_d \sqrt{n}$ for every $d \ge 2$ (including $\sqrt{n/6}$ for $a^2 \pm ab + b^2$, upgrading Füredi–Gyarmati 2026 from $\log n$ to $\sqrt{n}$) and for all reduced repunit forms $(a^k - b^k)/(a - b)$.
- **Theorem 4 (Symmetric positive-definite quadratic forms $\kappa x^2 + \lambda xy + \kappa y^2$):** proves $\omega^{\mathrm{red}} \gg_{\kappa, \lambda} \sqrt{n}$ for all $\kappa \ge 1$, $|\lambda| < 2\kappa$, $\gcd(\kappa, \lambda) = 1$, handling non-monic primes and infinite-order $p$-adic Hensel roots.
- **Theorem 5 (Sharp CND boundary):** proves $\log(x^2 + cxy + y^2)$ is CND on $(0, \infty)$ if and only if $c \in (-2, 2]$.

## Files and verification

- `PROOF.md`: complete, self-contained mathematical proof of Theorems 1–5.
- `body.md`: concise submission summary.
- `verify_primary.py` and `verify_independent.py`: two independent pure-Python-3-stdlib verification scripts (with positive and negative controls), run together via `sh run_all.sh` (~4.5 seconds).
- `NOTES.md`: full prior-art search log, failed attempts, and open questions.

## Use of AI

This repository — including all proofs in `PROOF.md`, summaries, and both Python verification scripts — was written by Google Gemini in Antigravity at Daniel Seijo's request, verified with independent Python scripts, and has not been reviewed by a human mathematician.
