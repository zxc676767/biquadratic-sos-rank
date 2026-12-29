# Quadratic Growth and Pataki–Barvinok Bounds for the Sum-of-Squares Rank of Biquadratic Forms: Disproof of the Zarankiewicz Conjecture

This repository contains the research manuscript (`paper.tex`, `paper.pdf`) and complete, self-contained **Lean 4.16.0** formal verification (zero `sorry`, zero custom axioms, zero external dependencies) disproving the Cui–Qi–Xu Zarankiewicz SOS-rank conjecture (arXiv:2602.07844, February 2026) and establishing sharp quadratic lower and upper bounds on $\operatorname{BSR}(m, n)$.

## Main Results

Let $\operatorname{BSR}(m, n)$ be the maximum sum-of-squares (SOS) rank of an $m \times n$ real SOS biquadratic form $P(x, y) = \sum_{k=1}^r (x^T A_k y)^2$, and let $z(m, n) = \operatorname{ex}(m, n; K_{2,2})$ be the Zarankiewicz number.

1. **Quadratic Lower Bound & Disproof of Cui–Qi–Xu (Theorem 1.1):**
   $$\operatorname{BSR}(m, n) \;\ge\; r_{\mathrm{lb}}(m, n) := \left\lceil mn + \frac{1}{2} - \sqrt{\Bigl(mn+\frac{1}{2}\Bigr)^2 - \frac{m(m+1)n(n+1)}{2}}\right\rceil \;\sim\; \Bigl(1 - \frac{1}{\sqrt{2}}\Bigr) mn.$$
   - Disproves $\operatorname{BSR}(m, n) = z(m, n)$ for **every $(3, n)$ with $n \ge 7$** (starting at $\operatorname{BSR}(3, 7) \ge 11 > 10 = z(3, 7)$).
   - Disproves $\operatorname{BSR}(n, n) = z(n, n)$ for **every $n \ge 9$** via Kővári–Sós–Turán (and at $n = 8$ using $z(8,8)=24 < 25$), with $\operatorname{BSR}(n, n) / z(n, n) = \Omega(\sqrt{n}) \to \infty$.
   - Disproves $\operatorname{BSR}(m, n) = z(m, n)$ for **every fixed $m \ge 3$** and all $n \ge m^2$, explaining why $m = 2$ ($2 - \sqrt{1} = 1$) was uniquely tight.
2. **Pataki–Barvinok Quadratic Upper Bound (Theorem 1.2):**
   $$\operatorname{BSR}(m, n) \;\le\; r_{\mathrm{ub}}(m, n) := \left\lfloor \frac{-1 + \sqrt{1 + 2m(m+1)n(n+1)}}{2}\right\rfloor \;\sim\; \frac{1}{\sqrt{2}}\, mn,$$
   strictly improving the previous best bound $mn - 2$ for **all $m, n \ge 4$** and **all $(3, n)$ with $n \ge 5$**.
3. **Symmetric Biquadratic Forms (Theorem 1.3):** Analogous quadratic lower and upper bounds for $\Pi$-equivariant decompositions of symmetric $n \times n$ biquadratic forms.

## Lean 4.16.0 Formal Verification

Run:
```bash
cd lean
lake build
```
All 14 main theorems in `lean/BiquadraticSOS.lean` build cleanly with zero `sorry` and zero custom axioms.
