# Quadratic Growth, Typical-versus-Maximal Separation, and Pataki–Barvinok Bounds for Biquadratic SOS Rank

[![Lean 4.16.0](https://img.shields.io/badge/Lean-4.16.0-blue)](lean/)
[![Zero Sorry](https://img.shields.io/badge/sorry-0-brightgreen)](lean/BiquadraticSOS.lean)
[![Zero Classical.choice](https://img.shields.io/badge/Classical.choice-0-brightgreen)](lean/BiquadraticSOS.lean)
[![Paper PDF](https://img.shields.io/badge/PDF-12%20pages-red)](paper.pdf)

Complete top-journal manuscript (`paper.tex`, `paper.pdf`) and **zero-dependency, zero-`sorry`, zero-`Classical.choice` Lean 4.16.0 formalization** (`20` kernel-audited theorems) refuting the Cui–Qi–Xu Zarankiewicz SOS-Rank Conjecture (`arXiv:2602.07844`), establishing the exact quadratic growth $\operatorname{BSR}(m,n) = \Theta(mn)$, and proving the **first strict separation between typical (generic) and maximal biquadratic SOS rank**.

## Main Results

1. **Theorem 1.1 (Quadratic Generic Lower Bound & Disproof of $\operatorname{BSR}(m,n)=z(m,n)$):**
   For all $m,n\ge 2$, Lebesgue-almost every $P\in\Sigma_{m,n}$ satisfies
   $$\operatorname{sos\text{-}rank}(P) \ge r_{\mathrm{lb}}(m,n) > \left(1 - \frac{1}{\sqrt{2}}\right)mn + \frac{1}{2}.$$
   Hence $\operatorname{BSR}(3,n) > z(3,n)$ for all $n\ge 7$ (starting at $\operatorname{BSR}(3,7)\ge 11 > 10 = z(3,7)$), $\operatorname{BSR}(n,n) > z(n,n)$ for all $n\ge 9$ (plus $(8,8)$), $\operatorname{BSR}(m,n) > z(m,n)$ for all $m\ge 3, n\ge m^2$, and $\operatorname{BSR}(n,n)/z(n,n) = \Omega(\sqrt{n}) \to \infty$.

2. **Theorem 1.2 (Pataki–Barvinok Quadratic Upper Bound):**
   $$\operatorname{BSR}(m,n) \le r_{\mathrm{ub}}(m,n) = \left\lfloor\frac{-1 + \sqrt{1 + 2m(m+1)n(n+1)}}{2}\right\rfloor \approx \frac{1}{\sqrt{2}}mn,$$
   strictly beating the previous best bound $mn - 2$ for all $m,n\ge 4$ and all $(3, n\ge 5)$.

3. **Theorem 1.3 (First Strict Separation Between Typical and Maximal SOS Rank):**
   Via an explicit sparse $\{0,1\}$-Jacobian surjectivity certificate at $(4,4)$ ($r=8, N=100$, certified over $\mathbb{Z}$ via an exact mod-$2$ left inverse $RJ \equiv I_{100} \pmod 2$ and constructive infinite descent in Lean 4), properness of $\Phi_r$, and the $9$-edge $C_4$-free form $P_{E_9}$, we prove
   $$\operatorname{trank}_{\min}(4,4) = 8 < 9 = z(4,4) \le \operatorname{BSR}(4,4) \le 13,$$
   establishing $(4,4)$ as the exact minimal dimension where generic and worst-case SOS ranks diverge.

4. **Theorems 1.5 & 1.6 (Symmetric Biquadratic & Universal $d$-Quadratic Multilinear Forms):**
   Full $\Pi$-equivariant symmetric bounds and universal $d$-quadratic bounds
   $$\left(1 - \sqrt{1 - 2^{1-d}}\right)M - O\!\left(\frac{M}{\min_j n_j}\right) \le \operatorname{MSR}(\mathbf{n}) \le 2^{(1-d)/2}M + O\!\left(\frac{M}{\min_j n_j}\right).$$

## Verification

```bash
cd lean
lake build
```
All `20` theorems in [`lean/BiquadraticSOS.lean`](lean/BiquadraticSOS.lean) pass `#print axioms` with `0 sorry`, `0 Classical.choice`, and `0` custom axioms.
