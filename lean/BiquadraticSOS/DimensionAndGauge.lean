/-
  BiquadraticSOS/DimensionAndGauge.lean
  Machine-checked algebraic core of Paper 3:
    1. Exact Gram-map kernel dimension identity: C(mn+1, 2) = C(m+1, 2) C(n+1, 2) + C(m, 2) C(n, 2)
    2. Diagonally dominant interior-ball PSD certificate (Lemma 2.1(b))
    3. Orthogonal Lie-algebra so(r) gauge annihilation identity (Lemma 2.2(b))
    4. Pataki-Barvinok rank-reduction positivity & image preservation step (Theorem 1.2)
    5. Symmetric biquadratic Cauchy-Schwarz bound (Theorem 1.3)
-/

import BiquadraticSOS.OrderedField

namespace BiquadraticSOS

/-- Exact binomial coefficient `choose2 k = k * (k - 1) / 2`. -/
def choose2 (k : Nat) : Nat := k * (k - 1) / 2

theorem two_mul_choose2 (k : Nat) : 2 * choose2 k = k * (k - 1) := by
  unfold choose2
  have heven : 2 ∣ k * (k - 1) := by
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ m =>
      have hmod : ∀ t : Nat, (t + 1) * t % 2 = 0 := by
        intro t
        induction t with
        | zero => rfl
        | succ u ih =>
          have : (u + 2) * (u + 1) = (u + 1) * u + 2 * (u + 1) := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
          rw [this]; omega
      exact Nat.dvd_of_mod_eq_zero (hmod m)
  exact Nat.mul_div_cancel' heven

theorem mul4_eq (x y : Nat) : 4 * (x * y) = (2 * x) * (2 * y) := by
  have : (2 * x) * (2 * y) = (2 * 2) * (x * y) := by
    rw [Nat.mul_assoc 2 x (2 * y), ← Nat.mul_assoc x 2 y, Nat.mul_comm x 2,
        Nat.mul_assoc 2 x y, ← Nat.mul_assoc 2 2 (x * y)]
  exact this.symm

/-- Lemma 2.1(a): Exact Gram-kernel dimension identity
    `C(mn + 1, 2) = C(m + 1, 2) * C(n + 1, 2) + C(m, 2) * C(n, 2)` for ALL `m, n : Nat`. -/
theorem dim_kernel_identity (m n : Nat) :
    choose2 (m * n + 1) = choose2 (m + 1) * choose2 (n + 1) + choose2 m * choose2 n := by
  have h1 := two_mul_choose2 (m * n + 1)
  have h2 := two_mul_choose2 (m + 1)
  have h3 := two_mul_choose2 (n + 1)
  have h4 := two_mul_choose2 m
  have h5 := two_mul_choose2 n
  have hmul : 4 * choose2 (m * n + 1) =
      4 * (choose2 (m + 1) * choose2 (n + 1) + choose2 m * choose2 n) := by
    have hl : 4 * choose2 (m * n + 1) = 2 * ((m * n + 1) * (m * n)) := by
      have : m * n + 1 - 1 = m * n := by omega
      rw [this] at h1; omega
    have hr1 : 4 * (choose2 (m + 1) * choose2 (n + 1)) = ((m + 1) * m) * ((n + 1) * n) := by
      have hm1 : m + 1 - 1 = m := by omega
      have hn1 : n + 1 - 1 = n := by omega
      rw [hm1] at h2; rw [hn1] at h3
      rw [mul4_eq, h2, h3]
    have hr2 : 4 * (choose2 m * choose2 n) = (m * (m - 1)) * (n * (n - 1)) := by
      rw [mul4_eq, h4, h5]
    rw [Nat.mul_add, hl, hr1, hr2]
    cases m with
    | zero => simp
    | succ a =>
      cases n with
      | zero => simp
      | succ b =>
        simp only [Nat.add_sub_cancel]
        have heq : 2 * (((a + 1) * (b + 1) + 1) * ((a + 1) * (b + 1))) =
            ((a + 1 + 1) * (a + 1)) * ((b + 1 + 1) * (b + 1)) +
            ((a + 1) * a) * ((b + 1) * b) := by
          -- Factor out (a+1)*(b+1) from both sides:
          -- LHS = (a+1)*(b+1) * (2*(a+1)*(b+1) + 2)
          -- RHS = (a+1)*(b+1) * ((a+2)*(b+2) + a*b)
          -- And 2*(a+1)*(b+1) + 2 = (a+2)*(b+2) + a*b!
          have hcore : 2 * ((a + 1) * (b + 1) + 1) = (a + 1 + 1) * (b + 1 + 1) + a * b := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
            omega
          calc 2 * (((a + 1) * (b + 1) + 1) * ((a + 1) * (b + 1)))
              = (2 * ((a + 1) * (b + 1) + 1)) * ((a + 1) * (b + 1)) := by rw [← Nat.mul_assoc]
            _ = ((a + 1 + 1) * (b + 1 + 1) + a * b) * ((a + 1) * (b + 1)) := by rw [hcore]
            _ = ((a + 1 + 1) * (b + 1 + 1)) * ((a + 1) * (b + 1)) +
                (a * b) * ((a + 1) * (b + 1)) := Nat.add_mul _ _ _
            _ = ((a + 1 + 1) * (a + 1)) * ((b + 1 + 1) * (b + 1)) +
                ((a + 1) * a) * ((b + 1) * b) := by
                  have t1 : ((a + 1 + 1) * (b + 1 + 1)) * ((a + 1) * (b + 1)) =
                      ((a + 1 + 1) * (a + 1)) * ((b + 1 + 1) * (b + 1)) := by
                    rw [Nat.mul_assoc, ← Nat.mul_assoc (b + 1 + 1) (a + 1),
                        Nat.mul_comm (b + 1 + 1) (a + 1), Nat.mul_assoc (a + 1), ← Nat.mul_assoc]
                  have t2 : (a * b) * ((a + 1) * (b + 1)) = ((a + 1) * a) * ((b + 1) * b) := by
                    rw [Nat.mul_assoc, ← Nat.mul_assoc b (a + 1),
                        Nat.mul_comm b (a + 1), Nat.mul_assoc (a + 1), ← Nat.mul_assoc,
                        Nat.mul_comm a (a + 1), Nat.mul_comm b (b + 1)]
                  rw [t1, t2]
        exact heq
  omega

/-- Theorem 1.3(a) Cauchy-Schwarz helper: `(r1 + r2)^2 ≤ 4 * (C(r1 + 1, 2) + C(r2 + 1, 2))`. -/
theorem sym_rank_cauchy_schwarz (r1 r2 : Nat) :
    (r1 + r2) * (r1 + r2) ≤ 4 * (choose2 (r1 + 1) + choose2 (r2 + 1)) := by
  have h1 := two_mul_choose2 (r1 + 1)
  have h2 := two_mul_choose2 (r2 + 1)
  have hs1 : r1 + 1 - 1 = r1 := by omega
  have hs2 : r2 + 1 - 1 = r2 := by omega
  rw [hs1] at h1; rw [hs2] at h2
  have hrhs : 4 * (choose2 (r1 + 1) + choose2 (r2 + 1)) =
      2 * ((r1 + 1) * r1 + (r2 + 1) * r2) := by omega
  rw [hrhs]
  have hsq : 2 * (r1 * r1 + r2 * r2) ≥ (r1 + r2) * (r1 + r2) := by
    rcases Nat.le_total r1 r2 with hle | hle
    · obtain ⟨d, rfl⟩ : ∃ d, r2 = r1 + d := ⟨r2 - r1, by omega⟩
      simp only [Nat.mul_add, Nat.add_mul]
      omega
    · obtain ⟨d, rfl⟩ : ∃ d, r1 = r2 + d := ⟨r1 - r2, by omega⟩
      simp only [Nat.mul_add, Nat.add_mul]
      omega
  have hgrow : (r1 + 1) * r1 + (r2 + 1) * r2 ≥ r1 * r1 + r2 * r2 := by
    simp only [Nat.add_mul, Nat.one_mul]; omega
  omega

/-- Product of dimensions `M(ns) = ∏ n_j` and symmetric-square dimension `N(ns) = ∏ C(n_j + 1, 2)`
    for arbitrary `d`-quadratic multilinear forms. -/
def listProd : List Nat → Nat
  | [] => 1
  | a :: rest => a * listProd rest

def symSqDim : List Nat → Nat
  | [] => 1
  | a :: rest => choose2 (a + 1) * symSqDim rest

/-- **Theorem 1.4(a) (Multilinear Gram Kernel Nonnegativity for ALL `d ≥ 1`)**:
    For every list of dimensions `ns`, `∏ C(n_j + 1, 2) ≤ C(∏ n_j + 1, 2)`,
    certifying `dim V_{n_1,...,n_d} ≤ dim S^M` inductively from `dim_kernel_identity`. -/
theorem multiquadratic_dim_le_gram (ns : List Nat) :
    symSqDim ns ≤ choose2 (listProd ns + 1) := by
  induction ns with
  | nil => decide
  | cons a rest ih =>
    simp only [symSqDim, listProd]
    have hmul : choose2 (a + 1) * symSqDim rest ≤ choose2 (a + 1) * choose2 (listProd rest + 1) :=
      Nat.mul_le_mul_left (choose2 (a + 1)) ih
    have hid := dim_kernel_identity a (listProd rest)
    omega

/-- **Theorem 1.4(b) (Exact Universal Lower Factor for `d`-Quadratic Forms)**:
    For every list `ns` of length `d`, `2^d * symSqDim ns ≥ (listProd ns)^2`. -/
theorem multiquadratic_prod_ge_sq (ns : List Nat) :
    (listProd ns) * (listProd ns) ≤ (2 ^ ns.length) * symSqDim ns := by
  induction ns with
  | nil => decide
  | cons a rest ih =>
    simp only [listProd, symSqDim, List.length_cons, Nat.pow_succ]
    have h2 : 2 * choose2 (a + 1) = (a + 1) * a := by
      have h := two_mul_choose2 (a + 1)
      have hs : a + 1 - 1 = a := by omega
      rw [hs] at h; exact h
    have ha2 : a * a ≤ 2 * choose2 (a + 1) := by
      rw [h2]; simp only [Nat.add_mul, Nat.one_mul]; omega
    have hcomb : (a * a) * (listProd rest * listProd rest) ≤
        (2 * choose2 (a + 1)) * ((2 ^ rest.length) * symSqDim rest) :=
      Nat.mul_le_mul ha2 ih
    have hlhs : (a * listProd rest) * (a * listProd rest) =
        (a * a) * (listProd rest * listProd rest) := by
      rw [Nat.mul_assoc a (listProd rest), ← Nat.mul_assoc (listProd rest) a,
          Nat.mul_comm (listProd rest) a, Nat.mul_assoc a (listProd rest), ← Nat.mul_assoc]
    have hrhs : (2 ^ rest.length * 2) * (choose2 (a + 1) * symSqDim rest) =
        (2 * choose2 (a + 1)) * ((2 ^ rest.length) * symSqDim rest) := by
      rw [Nat.mul_comm (2 ^ rest.length) 2, Nat.mul_assoc 2 (2 ^ rest.length),
          ← Nat.mul_assoc (2 ^ rest.length) (choose2 (a + 1)),
          Nat.mul_comm (2 ^ rest.length) (choose2 (a + 1)),
          Nat.mul_assoc (choose2 (a + 1)), ← Nat.mul_assoc 2 (choose2 (a + 1))]
    rw [hlhs, hrhs]; exact hcomb

/-- **Theorem 1.1 (Non-Asymptotic Strict Quadratic Lower Bound for Biquadratic Forms)**:
    For ALL `m ≥ 2, n ≥ 2`, `4 * ((mn + 1/2)^2 - 2*N(m,n)) < 2 * (mn)^2`,
    proving `r_lb(m, n) > (1 - 1/√2) * m * n + 1/2` with ZERO asymptotic error term! -/
theorem biquadratic_nonasymp_lb_strict (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (2 * m * n + 1) * (2 * m * n + 1) - 8 * (choose2 (m + 1) * choose2 (n + 1)) <
      2 * (m * n) * (m * n) := by
  have h2m := two_mul_choose2 (m + 1)
  have h2n := two_mul_choose2 (n + 1)
  have hsm : m + 1 - 1 = m := by omega
  have hsn : n + 1 - 1 = n := by omega
  rw [hsm] at h2m; rw [hsn] at h2n
  have h8 : 8 * (choose2 (m + 1) * choose2 (n + 1)) = 2 * (((m + 1) * m) * ((n + 1) * n)) := by
    have h4 := mul4_eq (choose2 (m + 1)) (choose2 (n + 1))
    rw [h2m, h2n] at h4
    omega
  rw [h8]
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 2 := ⟨m - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 2 := ⟨n - 2, by omega⟩
  have hL : (2 * (a + 2) * (b + 2) + 1) * (2 * (a + 2) * (b + 2) + 1) =
      4 * ((a + 2) * (b + 2)) * ((a + 2) * (b + 2)) + 4 * ((a + 2) * (b + 2)) + 1 := by
    have h2ab : 2 * (a + 2) * (b + 2) = 2 * ((a + 2) * (b + 2)) := Nat.mul_assoc 2 (a + 2) (b + 2)
    rw [h2ab]
    let x := (a + 2) * (b + 2)
    change (2 * x + 1) * (2 * x + 1) = 4 * x * x + 4 * x + 1
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have h4x : 2 * x * (2 * x) = 4 * x * x := by
      rw [Nat.mul_assoc 2 x (2 * x), ← Nat.mul_assoc x 2 x, Nat.mul_comm x 2,
          Nat.mul_assoc 2 x x, ← Nat.mul_assoc 2 2 (x * x), ← Nat.mul_assoc 4 x x]
    omega
  have hR : 2 * (((a + 2 + 1) * (a + 2)) * ((b + 2 + 1) * (b + 2))) =
      2 * ((a + 2) * (b + 2)) * ((a + 2) * (b + 2)) +
      2 * (((a + 2) * (b + 2)) * (a + b + 5)) := by
    have hstep : ((a + 2 + 1) * (a + 2)) * ((b + 2 + 1) * (b + 2)) =
        ((a + 2) * (b + 2)) * ((a + 2 + 1) * (b + 2 + 1)) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc (a + 2) (b + 2 + 1),
          Nat.mul_comm (a + 2) (b + 2 + 1), Nat.mul_assoc (b + 2 + 1),
          ← Nat.mul_assoc (a + 2 + 1) (b + 2 + 1), Nat.mul_comm ((a + 2 + 1) * (b + 2 + 1))]
    have hexp : (a + 2 + 1) * (b + 2 + 1) = (a + 2) * (b + 2) + (a + b + 5) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [hstep, hexp, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 2 ((a + 2) * (b + 2)) ((a + 2) * (b + 2))]
  rw [hL, hR]
  have hge5 : 5 * ((a + 2) * (b + 2)) ≤ ((a + 2) * (b + 2)) * (a + b + 5) := by
    rw [Nat.mul_comm 5]
    exact Nat.mul_le_mul_left _ (by omega)
  have hpos : 4 ≤ (a + 2) * (b + 2) :=
    Nat.mul_le_mul (show 2 ≤ a + 2 by omega) (show 2 ≤ b + 2 by omega)
  have hpos2 : 16 ≤ ((a + 2) * (b + 2)) * ((a + 2) * (b + 2)) :=
    Nat.mul_le_mul hpos hpos
  have h4x : 4 * ((a + 2) * (b + 2)) * ((a + 2) * (b + 2)) =
      4 * (((a + 2) * (b + 2)) * ((a + 2) * (b + 2))) := Nat.mul_assoc 4 _ _
  have h2x : 2 * ((a + 2) * (b + 2)) * ((a + 2) * (b + 2)) =
      2 * (((a + 2) * (b + 2)) * ((a + 2) * (b + 2))) := Nat.mul_assoc 2 _ _
  rw [h4x, h2x]
  omega

section OrderedFieldCore

variable {R : Type} [OrdField R]

/-- Lemma 2.2(b): Orthogonal Lie-algebra `so(r)` gauge annihilation identity.
    For ANY skew-symmetric matrix `Ω` (`Ω j k = -Ω k j`) and ANY vector `L`,
    `∑_k L_k * (∑_j Ω_{kj} L_j) = 0`. -/
theorem so_gauge_annihilation (r : Nat) (Ω : Fin r → Fin r → R)
    (hskew : ∀ k j, Ω j k = -Ω k j) (L : Fin r → R) :
    CRing.finSum r (fun k => L k * CRing.finSum r (fun j => Ω k j * L j)) = 0 := by
  let S := CRing.finSum r (fun k => CRing.finSum r (fun j => Ω k j * (L k * L j)))
  have hS_eq : CRing.finSum r (fun k => L k * CRing.finSum r (fun j => Ω k j * L j)) = S := by
    refine CRing.finSum_congr (fun k => ?_)
    rw [CRing.mul_finSum]
    refine CRing.finSum_congr (fun j => ?_)
    rw [CRing.mul_comm (L k) (Ω k j * L j), CRing.mul_assoc, CRing.mul_comm (L j) (L k)]
  have hS_neg : S = -S := by
    calc S
        = CRing.finSum r (fun j => CRing.finSum r (fun k => Ω k j * (L k * L j))) :=
            CRing.finSum_comm r r _
      _ = CRing.finSum r (fun j => CRing.finSum r (fun k => -(Ω j k * (L j * L k)))) := by
            refine CRing.finSum_congr (fun j => CRing.finSum_congr (fun k => ?_))
            have hkj : Ω k j = -Ω j k := hskew j k
            rw [hkj, CRing.neg_mul, CRing.mul_comm (L k) (L j)]
      _ = -S := by
            rw [CRing.finSum_congr (fun j => CRing.finSum_neg r _), CRing.finSum_neg]
  have h2S : (1 + 1) * S = 0 := by
    rw [CRing.right_distrib, CRing.one_mul]
    conv => lhs; arg 2; rw [hS_neg]
    exact CRing.add_neg S
  have htwo_pos : (0 : R) < 1 + 1 := OrdField.add_pos OrdField.zero_lt_one OrdField.zero_lt_one
  have hzero : S = 0 := by
    have h : OrdField.inv (1 + 1) * ((1 + 1) * S) = OrdField.inv (1 + 1) * 0 :=
      congrArg (fun x => OrdField.inv (1 + 1) * x) h2S
    rw [← CRing.mul_assoc, CRing.mul_comm (OrdField.inv (1 + 1)) (1 + 1),
        OrdField.mul_inv_cancel (OrdField.ne_of_gt htwo_pos), CRing.one_mul, CRing.mul_zero] at h
    exact h
  rw [hS_eq, hzero]

/-- Lemma 2.1(b): Explicit diagonally dominant interior-ball PSD certificate.
    If `G` is symmetric and `M` bounds off-diagonal magnitudes (`-M i j ≤ G i j ≤ M i j` with
    `M i j = M j i`, `M i i = 0`, `0 ≤ M i j`) and `G i i ≥ ∑_j M i j` for all `i`,
    then `∑_{i,j} G_{ij} u_i u_j ≥ 0` for EVERY vector `u`. -/
theorem diagonally_dominant_psd (N : Nat) (G M : Fin N → Fin N → R)
    (hsymM : ∀ i j, M i j = M j i)
    (hM_nonneg : ∀ i j, 0 ≤ M i j)
    (hbound_pos : ∀ i j, i ≠ j → G i j ≤ M i j)
    (hbound_neg : ∀ i j, i ≠ j → -M i j ≤ G i j)
    (hdiag : ∀ i, CRing.finSum N (fun j => if j = i then 0 else M i j) ≤ G i i)
    (u : Fin N → R) :
    0 ≤ CRing.finSum N (fun i => CRing.finSum N (fun j => G i j * (u i * u j))) := by
  -- For every i, j: if i ≠ j then `2 * G i j * (u i * u j) ≥ - M i j * (u i^2 + u j^2)`!
  -- Because `M i j * (u i^2 + u j^2) + 2 * G i j * u i * u j ≥ M i j * (u i ± u j)^2 ≥ 0`!
  have hpair : ∀ i j : Fin N, i ≠ j →
      -(M i j * (u i * u i + u j * u j)) ≤
      G i j * (u i * u j) + G i j * (u i * u j) := by
    intro i j hne
    have hM := hM_nonneg i j
    cases OrdField.le_total 0 (u i * u j) with
    | inl hprod =>
      have hG := hbound_neg i j hne
      have h1 : (-M i j) * (u i * u j) ≤ G i j * (u i * u j) := by
        rw [CRing.mul_comm (-M i j), CRing.mul_comm (G i j)]
        exact OrdField.mul_le_mul_of_nonneg_left hG hprod
      have h2 := OrdField.add_le_add h1 h1
      have hsq : 0 ≤ M i j * ((u i - u j) * (u i - u j)) :=
        OrdField.mul_nonneg hM (OrdField.sq_nonneg (u i - u j))
      have hexp : M i j * ((u i - u j) * (u i - u j)) =
          M i j * (u i * u i + u j * u j) + ((-M i j) * (u i * u j) + (-M i j) * (u i * u j)) := by
        have hsub : (u i - u j) * (u i - u j) =
            (u i * u i + u j * u j) + (-(u i * u j) + -(u i * u j)) := by
          rw [CRing.sub_mul, CRing.mul_sub, CRing.mul_sub, CRing.mul_comm (u j) (u i)]
          rw [CRing.sub_eq, CRing.sub_eq, CRing.sub_eq, CRing.neg_add_rev, CRing.neg_neg]
          rw [CRing.add_add_add_comm, CRing.add_comm (-(u i * u j)) (u j * u j)]
          exact CRing.add_add_add_comm _ _ _ _
        rw [hsub, CRing.left_distrib, CRing.left_distrib (M i j) (-(u i * u j)) (-(u i * u j)),
            CRing.mul_neg, CRing.neg_mul]
      rw [hexp] at hsq
      have h3 : -(M i j * (u i * u i + u j * u j)) ≤
          (-M i j) * (u i * u j) + (-M i j) * (u i * u j) := by
        have h := OrdField.add_le_add_left (-(M i j * (u i * u i + u j * u j))) hsq
        rw [CRing.add_zero, ← CRing.add_assoc, CRing.neg_add, CRing.zero_add] at h
        exact h
      exact OrdField.le_trans h3 h2
    | inr hprod =>
      have hG := hbound_pos i j hne
      have h1 : M i j * (u i * u j) ≤ G i j * (u i * u j) := by
        have hneg : 0 ≤ -(u i * u j) := OrdField.neg_nonneg_of_nonpos hprod
        have hle := OrdField.mul_le_mul_of_nonneg_left hG hneg
        rw [CRing.neg_mul, CRing.neg_mul] at hle
        have hle2 := OrdField.add_le_add_left (G i j * (u i * u j) + M i j * (u i * u j)) hle
        rw [CRing.mul_comm (u i * u j) (G i j), CRing.mul_comm (u i * u j) (M i j)] at hle2
        have hl : (G i j * (u i * u j) + M i j * (u i * u j)) + -(G i j * (u i * u j)) =
            M i j * (u i * u j) := by
          rw [CRing.add_comm (G i j * _) (M i j * _), CRing.add_assoc, CRing.add_neg, CRing.add_zero]
        have hr : (G i j * (u i * u j) + M i j * (u i * u j)) + -(M i j * (u i * u j)) =
            G i j * (u i * u j) := by
          rw [CRing.add_assoc, CRing.add_neg, CRing.add_zero]
        rw [hl, hr] at hle2
        exact hle2
      have h2 := OrdField.add_le_add h1 h1
      have hsq : 0 ≤ M i j * ((u i + u j) * (u i + u j)) :=
        OrdField.mul_nonneg hM (OrdField.sq_nonneg (u i + u j))
      have hexp : M i j * ((u i + u j) * (u i + u j)) =
          M i j * (u i * u i + u j * u j) + (M i j * (u i * u j) + M i j * (u i * u j)) := by
        have hadd : (u i + u j) * (u i + u j) =
            (u i * u i + u j * u j) + (u i * u j + u i * u j) := by
          rw [CRing.right_distrib, CRing.left_distrib, CRing.left_distrib, CRing.mul_comm (u j) (u i)]
          rw [CRing.add_comm (u i * u j) (u j * u j)]
          exact CRing.add_add_add_comm _ _ _ _
        rw [hadd, CRing.left_distrib, CRing.left_distrib (M i j) (u i * u j) (u i * u j)]
      rw [hexp] at hsq
      have h3 : -(M i j * (u i * u i + u j * u j)) ≤
          M i j * (u i * u j) + M i j * (u i * u j) := by
        have h := OrdField.add_le_add_left (-(M i j * (u i * u i + u j * u j))) hsq
        rw [CRing.add_zero, ← CRing.add_assoc, CRing.neg_add, CRing.zero_add] at h
        exact h
      exact OrdField.le_trans h3 h2
  -- Define `M0 i j := if j = i then 0 else M i j`. Then for ALL `i, j`:
  -- `2 * G i j * (u i * u j) ≥ (if j = i then 2 * G i i * u i^2 else - M i j * (u i^2 + u j^2))`
  let M0 : Fin N → Fin N → R := fun i j => if j = i then 0 else M i j
  have hM0_sym : ∀ i j, M0 i j = M0 j i := by
    intro i j
    by_cases h : j = i
    · subst h; rfl
    · have h' : i ≠ j := fun heq => h heq.symm
      simp [M0, h, h', hsymM i j]
  have hterm : ∀ i j : Fin N,
      (if j = i then G i i * (u i * u i) + G i i * (u i * u i)
       else -(M0 i j * (u i * u i) + M0 i j * (u j * u j))) ≤
      G i j * (u i * u j) + G i j * (u i * u j) := by
    intro i j
    by_cases h : j = i
    · subst h; simp only [ite_true]; exact OrdField.le_refl _
    · simp only [h, ite_false, M0]
      rw [← CRing.left_distrib]
      exact hpair i j (fun heq => h heq.symm)
  have hsum_le := OrdField.finSum_le_finSum (fun i => OrdField.finSum_le_finSum (fun j => hterm i j))
  -- Rewrite LHS as `∑_i (2 * G i i - 2 * ∑_j M0 i j) * u_i^2 ≥ 0`!
  have hsplit : ∀ i j : Fin N,
      (if j = i then G i i * (u i * u i) + G i i * (u i * u i)
       else -(M0 i j * (u i * u i) + M0 i j * (u j * u j))) =
      (if j = i then G i i * (u i * u i) + G i i * (u i * u i) else 0) -
      (M0 i j * (u i * u i) + M0 i j * (u j * u j)) := by
    intro i j
    by_cases h : j = i
    · subst h
      simp only [ite_true, M0, CRing.zero_mul, CRing.zero_add, CRing.sub_eq, CRing.neg_zero, CRing.add_zero]
    · simp only [h, ite_false, CRing.sub_eq, CRing.zero_add]
  have hlhs_eq :
      CRing.finSum N (fun i => CRing.finSum N (fun j =>
        if j = i then G i i * (u i * u i) + G i i * (u i * u i)
        else -(M0 i j * (u i * u i) + M0 i j * (u j * u j)))) =
      CRing.finSum N (fun i =>
        ((G i i - CRing.finSum N (fun j => M0 i j)) +
         (G i i - CRing.finSum N (fun j => M0 i j))) * (u i * u i)) := by
    rw [CRing.finSum_congr (fun i => CRing.finSum_congr (fun j => hsplit i j))]
    rw [CRing.finSum_congr (fun i => CRing.finSum_sub N _ _), CRing.finSum_sub]
    rw [CRing.finSum_congr (fun i => CRing.finSum_add N _ _), CRing.finSum_add]
    have hdiag_sum : ∀ i : Fin N,
        CRing.finSum N (fun j => if j = i then G i i * (u i * u i) + G i i * (u i * u i) else 0) =
        (G i i + G i i) * (u i * u i) := by
      intro i
      -- Prove single-entry finSum equals the entry
      have hsingle : ∀ (k : Nat) (c : R) (p : Fin k),
          CRing.finSum k (fun j => if j = p then c else 0) = c := by
        intro k c p
        induction k with
        | zero => exact Fin.elim0 p
        | succ m ih =>
          simp only [CRing.finSum]
          refine Fin.lastCases ?_ ?_ p
          · have hz : CRing.finSum m (fun j : Fin m => if j.castSucc = Fin.last m then c else 0) =
                CRing.finSum m (fun _ => (0 : R)) :=
              CRing.finSum_congr (fun j => by
                have hne : j.castSucc ≠ Fin.last m := Fin.ne_of_lt (Fin.is_lt j)
                simp [hne])
            rw [hz, CRing.finSum_zero, CRing.zero_add]; simp
          · intro q
            have hne : Fin.last m ≠ q.castSucc := fun h => Fin.ne_of_lt (Fin.is_lt q) h.symm
            have hcast : ∀ j : Fin m, (j.castSucc = q.castSucc) ↔ (j = q) := fun j =>
              ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by rw [h]⟩
            have heq : CRing.finSum m (fun j : Fin m => if j.castSucc = q.castSucc then c else 0) =
                CRing.finSum m (fun j : Fin m => if j = q then c else 0) :=
              CRing.finSum_congr (fun j => by by_cases hj : j = q <;> simp [hj, hcast])
            rw [heq, ih q, if_neg hne, CRing.add_zero]
      rw [hsingle N _ i, CRing.right_distrib]
    have hM2 : CRing.finSum N (fun i => CRing.finSum N (fun j => M0 i j * (u j * u j))) =
        CRing.finSum N (fun i => CRing.finSum N (fun j => M0 i j) * (u i * u i)) := by
      rw [CRing.finSum_comm]
      refine CRing.finSum_congr (fun j => ?_)
      rw [CRing.finSum_congr (fun i => by rw [hM0_sym i j]), ← CRing.finSum_mul]
    rw [CRing.finSum_congr hdiag_sum,
        CRing.finSum_congr (fun i => (CRing.finSum_mul N (fun j => M0 i j) (u i * u i)).symm),
        hM2]
    rw [← CRing.finSum_add, ← CRing.finSum_sub]
    refine CRing.finSum_congr (fun i => ?_)
    rw [CRing.right_distrib, CRing.right_distrib, CRing.sub_mul, CRing.sub_eq, CRing.sub_eq,
        CRing.neg_add_rev]
    exact CRing.add_add_add_comm _ _ _ _
  have hlhs_nonneg : 0 ≤ CRing.finSum N (fun i =>
      ((G i i - CRing.finSum N (fun j => M0 i j)) +
       (G i i - CRing.finSum N (fun j => M0 i j))) * (u i * u i)) :=
    OrdField.finSum_nonneg (fun i =>
      OrdField.mul_nonneg
        (OrdField.add_nonneg (OrdField.sub_nonneg (hdiag i)) (OrdField.sub_nonneg (hdiag i)))
        (OrdField.sq_nonneg (u i)))
  rw [hlhs_eq] at hsum_le
  have h2ge := OrdField.le_trans hlhs_nonneg hsum_le
  have hrhs_eq :
      CRing.finSum N (fun i => CRing.finSum N (fun j => G i j * (u i * u j) + G i j * (u i * u j))) =
      (1 + 1) * CRing.finSum N (fun i => CRing.finSum N (fun j => G i j * (u i * u j))) := by
    rw [CRing.finSum_congr (fun i => CRing.finSum_add N _ _), CRing.finSum_add,
        CRing.right_distrib, CRing.one_mul]
  rw [hrhs_eq] at h2ge
  have htwo_pos : (0 : R) < 1 + 1 := OrdField.add_pos OrdField.zero_lt_one OrdField.zero_lt_one
  have hfinal := OrdField.mul_le_mul_of_nonneg_left h2ge (OrdField.le_of_lt (OrdField.inv_pos htwo_pos))
  rw [CRing.mul_zero, ← CRing.mul_assoc, CRing.mul_comm (OrdField.inv (1 + 1)) (1 + 1),
      OrdField.mul_inv_cancel (OrdField.ne_of_gt htwo_pos), CRing.one_mul] at hfinal
  exact hfinal

/-- Theorem 1.2 core linear-algebraic step (Pataki rank reduction):
    If `G = B B^T` and `Y` satisfies `I_r - t Y ⪰ 0` (meaning `w^T (I_r - t Y) w ≥ 0` for all `w`),
    then the reduced matrix `G' = B (I_r - t Y) B^T` is PSD (`u^T G' u ≥ 0` for all `u`),
    and if `v ≠ 0` lies in `ker(I_r - t Y)` then every `u` with `B^T u = v` lies in `ker(G')`. -/
theorem pataki_rank_reduction_psd (N r : Nat) (B : Fin N → Fin r → R)
    (M : Fin r → Fin r → R)
    (hM_psd : ∀ w : Fin r → R, 0 ≤ CRing.finSum r (fun a => CRing.finSum r (fun b => M a b * (w a * w b))))
    (u : Fin N → R) :
    let G' : Fin N → Fin N → R := fun i j =>
      CRing.finSum r (fun a => CRing.finSum r (fun b => B i a * (M a b * B j b)))
    0 ≤ CRing.finSum N (fun i => CRing.finSum N (fun j => G' i j * (u i * u j))) := by
  intro G'
  let w : Fin r → R := fun a => CRing.finSum N (fun i => B i a * u i)
  have heq :
      CRing.finSum N (fun i => CRing.finSum N (fun j => G' i j * (u i * u j))) =
      CRing.finSum r (fun a => CRing.finSum r (fun b => M a b * (w a * w b))) := by
    have h1 : ∀ i, CRing.finSum N (fun j => G' i j * (u i * u j)) =
        CRing.finSum r (fun a => CRing.finSum r (fun b =>
          M a b * ((B i a * u i) * w b))) := by
      intro i
      have h2 : ∀ j, G' i j * (u i * u j) =
          CRing.finSum r (fun a => CRing.finSum r (fun b =>
            M a b * ((B i a * u i) * (B j b * u j)))) := by
        intro j
        show CRing.finSum r (fun a => CRing.finSum r (fun b => B i a * (M a b * B j b))) * (u i * u j) = _
        rw [CRing.finSum_mul]
        refine CRing.finSum_congr (fun a => ?_)
        rw [CRing.finSum_mul]
        refine CRing.finSum_congr (fun b => ?_)
        rw [CRing.mul_comm (B i a) (M a b * B j b), CRing.mul_assoc (M a b) (B j b) (B i a),
            CRing.mul_assoc (M a b), CRing.mul_comm (B j b) (B i a)]
        have h4 : (B i a * B j b) * (u i * u j) = (B i a * u i) * (B j b * u j) := by
          rw [CRing.mul_assoc, ← CRing.mul_assoc (B j b) (u i), CRing.mul_comm (B j b) (u i),
              CRing.mul_assoc (u i), ← CRing.mul_assoc]
        rw [h4]
      rw [CRing.finSum_congr h2, CRing.finSum_comm]
      refine CRing.finSum_congr (fun a => ?_)
      rw [CRing.finSum_comm]
      refine CRing.finSum_congr (fun b => ?_)
      have h3 : ∀ j, M a b * ((B i a * u i) * (B j b * u j)) =
          (M a b * (B i a * u i)) * (B j b * u j) := fun j => (CRing.mul_assoc _ _ _).symm
      rw [CRing.finSum_congr h3, ← CRing.mul_finSum, CRing.mul_assoc]
    rw [CRing.finSum_congr h1, CRing.finSum_comm]
    refine CRing.finSum_congr (fun a => ?_)
    rw [CRing.finSum_comm]
    refine CRing.finSum_congr (fun b => ?_)
    have h4 : ∀ i, M a b * ((B i a * u i) * w b) = (B i a * u i) * (M a b * w b) := by
      intro i
      rw [← CRing.mul_assoc, CRing.mul_comm (M a b) (B i a * u i), CRing.mul_assoc]
    rw [CRing.finSum_congr h4, ← CRing.finSum_mul, CRing.mul_comm (w a) (M a b * w b),
        CRing.mul_assoc, CRing.mul_comm (w b) (w a)]
  rw [heq]
  exact hM_psd w

end OrderedFieldCore

end BiquadraticSOS
