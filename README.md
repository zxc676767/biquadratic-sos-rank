# Quadratic Growth and Pataki–Barvinok Bounds for the Sum-of-Squares Rank of Biquadratic and Multilinear $d$-Quadratic Forms: Disproof of the Zarankiewicz Conjecture

Research manuscript ([`paper.tex`](paper.tex), [`paper.pdf`](paper.pdf)) and self-contained, zero-dependency, zero-`sorry` **Lean 4.16.0** formal verification ([`lean/`](lean/)) disproving the Cui–Qi–Xu Zarankiewicz SOS-rank conjecture (`arXiv:2602.07844`) and determining the exact quadratic order of $\operatorname{BSR}(m,n)$ and general $d$-quadratic multilinear SOS ranks $\operatorname{MSR}(n_1,\dots,n_d)$.

## Main Results

1. **Quadratic Lower Bound & Disproof of the Zarankiewicz Conjecture (Theorem 1.1):** For all $m,n\ge 2$, Lebesgue-almost every SOS biquadratic form satisfies
   $$\operatorname{BSR}(m,n) \;\ge\; r_{\mathrm{lb}}(m,n) = \left\lceil mn+\tfrac{1}{2}-\sqrt{\bigl(mn+\tfrac{1}{2}\bigr)^2 - \tfrac{m(m+1)n(n+1)}{2}}\right\rceil \;>\; \left(1-\frac{1}{\sqrt{2}}\right)mn + \frac{1}{2}$$
   (holding **non-asymptotically** for every $m,n\ge 2$). In particular, $\operatorname{BSR}(3,n)>z(3,n)$ for all $n\ge 7$ (starting at $\operatorname{BSR}(3,7)\ge 11>10=z(3,7)$), $\operatorname{BSR}(n,n)>z(n,n)$ for all $n\ge 9$ (and $n=8$ via $z(8,8)=24$), and $\operatorname{BSR}(n,n)/z(n,n)=\Omega(\sqrt{n})\to\infty$.
2. **Pataki–Barvinok Upper Bound (Theorem 1.2):** $\operatorname{BSR}(m,n)\le r_{\mathrm{ub}}(m,n) = \bigl\lfloor\frac{-1+\sqrt{1+2m(m+1)n(n+1)}}{2}\bigr\rfloor = \frac{1}{\sqrt{2}}mn + O(m+n)$, strictly beating the previous best bound $mn-2$ for all $m,n\ge 4$ and all $(3,n)$ with $n\ge 5$.
3. **Symmetric Biquadratic Forms (Theorem 1.3):** Exact $\Pi$-equivariant Pataki–Barvinok and $\mathfrak{so}(r_+)\oplus\mathfrak{so}(r_-)$ gauge bounds yielding $(1-\frac{1}{\sqrt{2}})n^2 - O(n) \le \operatorname{SBSR}_\pm(n) \le \frac{1}{\sqrt{2}}n^2 + O(n)$ and $\operatorname{SBSR}_+(n)\le \frac{1}{2}n^2 + O(n)$.
4. **Universal Extension to $d$-Quadratic Multilinear Forms (Theorem 1.4):** For arbitrary $d\ge 2$ and $\mathbf{n}=(n_1,\dots,n_d)$ ($M=\prod n_j$),
   $$\left(1-\sqrt{1-2^{1-d}}\right)M - O\!\left(\frac{M}{\min_j n_j}\right) \;\le\; \operatorname{MSR}(\mathbf{n}) \;\le\; 2^{\frac{1-d}{2}}M + O\!\left(\frac{M}{\min_j n_j}\right).$$

## Machine-Checked Verification (Lean 4.16.0 — 17 Audited Theorems)

All 17 core theorems in [`BiquadraticSOS.lean`](lean/BiquadraticSOS.lean) build with zero `sorry`, zero custom axioms, and zero external dependencies:

```bash
cd lean
lake build
```
