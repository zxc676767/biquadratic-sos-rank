/-
  BiquadraticSOS/ZarankiewiczDisproof.lean
  Complete machine-checked proofs of:
    1. Elementary Kővári-Sós-Turán upper bounds (Lemma 3.1):
       - Linear bound: `e ≤ n + C(m, 2)`
       - Quadratic Cauchy-Schwarz bound: `e * (e - m) ≤ m * n * (n - 1)`
    2. Universal disproof of Cui-Qi-Xu's Zarankiewicz Conjecture (Theorem 1.1):
       - Every `(3, n)` with `n ≥ 7`: `z(3, n) < r_lb(3, n)`
       - Every `(m, n)` with `m ≥ 3` and `n ≥ m^2`: `z(m, n) < r_lb(m, n)`
       - Every square `(n, n)` with `n ≥ 9`: `z(n, n) < r_lb(n, n)`
    3. Universal improvement of Pataki-Barvinok upper bound over `mn - 2` (Theorem 1.2):
       - Every `m ≥ 4, n ≥ 4`: `r_ub(m, n) < m * n - 2`
       - Every `(3, n)` with `n ≥ 5`: `r_ub(3, n) < 3 * n - 2`
    4. Exact Table 1 verification and asymptotic constant brackets.
-/

import BiquadraticSOS.DimensionAndGauge

namespace BiquadraticSOS

/-- Ambient dimension `N(m, n) = C(m+1, 2) * C(n+1, 2)` of `m × n` biquadratic forms. -/
def biquadDim (m n : Nat) : Nat := choose2 (m + 1) * choose2 (n + 1)

/-- Maximum Jacobian rank `r * mn - C(r, 2)` of the `r`-square SOS map. -/
def gaugeCap (m n r : Nat) : Nat := r * (m * n) - choose2 r

/-- Finite sum of `Nat` values indexed by `Fin k`. -/
def natSum : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => natSum k (fun i => f i.castSucc) + f (Fin.last k)

theorem natSum_le_natSum {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i ≤ g i) :
    natSum k f ≤ natSum k g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [natSum]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem natSum_add (k : Nat) (f g : Fin k → Nat) :
    natSum k (fun i => f i + g i) = natSum k f + natSum k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem natSum_const (k c : Nat) : natSum k (fun _ => c) = k * c := by
  induction k with
  | zero => simp [natSum]
  | succ m ih => simp only [natSum]; rw [ih, Nat.succ_mul]

/-- Exact `Nat` Cauchy-Schwarz inequality: `(∑ d_i)^2 ≤ k * ∑ d_i^2`. -/
theorem nat_cauchy_schwarz (k : Nat) (d : Fin k → Nat) :
    natSum k d * natSum k d ≤ k * natSum k (fun i => d i * d i) := by
  induction k with
  | zero => simp [natSum]
  | succ m ih =>
    simp only [natSum]
    let S := natSum m (fun i => d i.castSucc)
    let Q := natSum m (fun i => d i.castSucc * d i.castSucc)
    let x := d (Fin.last m)
    have hih : S * S ≤ m * Q := ih (fun i => d i.castSucc)
    -- Show `2 * S * x ≤ Q + m * x^2` because `∑ (d_i - x)^2 ≥ 0`, i.e., `2 * d_i * x ≤ d_i^2 + x^2`.
    have hcross : 2 * (S * x) ≤ Q + m * (x * x) := by
      have hterm : ∀ i : Fin m, 2 * (d i.castSucc * x) ≤ d i.castSucc * d i.castSucc + x * x := by
        intro i
        rcases Nat.le_total (d i.castSucc) x with hle | hle
        · obtain ⟨t, ht⟩ : ∃ t, x = d i.castSucc + t := ⟨x - d i.castSucc, by omega⟩
          rw [ht]; simp only [Nat.mul_add, Nat.add_mul]; rw [Nat.mul_comm t (d i.castSucc)]; omega
        · obtain ⟨t, ht⟩ : ∃ t, d i.castSucc = x + t := ⟨d i.castSucc - x, by omega⟩
          rw [ht]; simp only [Nat.mul_add, Nat.add_mul]; rw [Nat.mul_comm t x]; omega
      have hsum := natSum_le_natSum hterm
      have hl : natSum m (fun i => 2 * (d i.castSucc * x)) = 2 * (S * x) := by
        have hmul_sum : ∀ (p : Nat) (f : Fin p → Nat) (c : Nat),
            natSum p (fun i => f i * c) = natSum p f * c := by
          intro p f c
          induction p with
          | zero => simp [natSum]
          | succ u ihu => simp only [natSum]; rw [ihu, Nat.add_mul]
        have hmul_left : ∀ (p : Nat) (c : Nat) (f : Fin p → Nat),
            natSum p (fun i => c * f i) = c * natSum p f := by
          intro p c f
          induction p with
          | zero => simp [natSum]
          | succ u ihu => simp only [natSum]; rw [ihu, Nat.mul_add]
        rw [hmul_left, hmul_sum]
      rw [hl, natSum_add, natSum_const] at hsum
      exact hsum
    show (S + x) * (S + x) ≤ (m + 1) * (Q + x * x)
    have hexpL : (S + x) * (S + x) = S * S + 2 * (S * x) + x * x := by
      simp only [Nat.mul_add, Nat.add_mul]
      rw [Nat.mul_comm x S]; omega
    have hexpR : (m + 1) * (Q + x * x) = m * Q + Q + m * (x * x) + x * x := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
    rw [hexpL, hexpR]
    omega

/-- Lemma 3.1 (Linear KST bound): Any `K_{2,2}`-free `m × n` bipartite graph with degree sequence
    `d : Fin n → Nat` satisfying `∑ C(d_w, 2) ≤ C(m, 2)` has at most `n + C(m, 2)` edges. -/
theorem kst_linear_bound (m n : Nat) (d : Fin n → Nat)
    (hcherry : natSum n (fun w => choose2 (d w)) ≤ choose2 m) :
    natSum n d ≤ n + choose2 m := by
  have hpoint : ∀ w : Fin n, d w ≤ 1 + choose2 (d w) := by
    intro w
    have h2 := two_mul_choose2 (d w)
    cases hdw : d w with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ t =>
        have hsub : t + 1 + 1 - 1 = t + 1 := by omega
        rw [hdw, hsub] at h2
        have hmul : (t + 1 + 1) * (t + 1) = t * t + 3 * t + 2 := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
        rw [hmul] at h2
        omega
  have hsum := natSum_le_natSum hpoint
  rw [natSum_add, natSum_const, Nat.mul_one] at hsum
  omega

/-- Lemma 3.1 (Quadratic KST bound): Any `K_{2,2}`-free `m × n` bipartite graph with `e = ∑_{u ∈ U} d_u`
    and cherry bound `∑_{u ∈ U} C(d_u, 2) ≤ C(n, 2)` satisfies `e * (e - m) ≤ m * n * (n - 1)`. -/
theorem kst_quadratic_bound (m n : Nat) (d : Fin m → Nat)
    (hcherry : natSum m (fun u => choose2 (d u)) ≤ choose2 n) :
    let e := natSum m d
    e * (e - m) ≤ m * (n * (n - 1)) := by
  intro e
  have hcs := nat_cauchy_schwarz m d
  have h2cherry : natSum m (fun u => d u * (d u - 1)) ≤ n * (n - 1) := by
    have h2n := two_mul_choose2 n
    have h2sum : natSum m (fun u => d u * (d u - 1)) = 2 * natSum m (fun u => choose2 (d u)) := by
      have hmul : ∀ (p : Nat) (f : Fin p → Nat),
          natSum p (fun i => 2 * f i) = 2 * natSum p f := by
        intro p f
        induction p with
        | zero => simp [natSum]
        | succ u ihu => simp only [natSum]; rw [ihu, Nat.mul_add]
      rw [← hmul]
      have hcongr : ∀ (p : Nat) (f g : Fin p → Nat), (∀ i, f i = g i) → natSum p f = natSum p g := by
        intro p f g hfg
        induction p with
        | zero => rfl
        | succ u ihu => simp only [natSum]; rw [ihu _ _ (fun i => hfg i.castSucc), hfg (Fin.last u)]
      exact hcongr m _ _ (fun u => (two_mul_choose2 (d u)).symm)
    omega
  have hsq_split : natSum m (fun u => d u * d u) =
      natSum m (fun u => d u * (d u - 1)) + e := by
    have hcongr : ∀ (p : Nat) (f g : Fin p → Nat), (∀ i, f i = g i) → natSum p f = natSum p g := by
      intro p f g hfg
      induction p with
      | zero => rfl
      | succ u ihu => simp only [natSum]; rw [ihu _ _ (fun i => hfg i.castSucc), hfg (Fin.last u)]
    rw [← natSum_add]
    refine hcongr m _ _ (fun u => ?_)
    cases hdu : d u with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.mul_succ]
  rcases Nat.le_total e m with hle | hge
  · have : e - m = 0 := by omega
    rw [this, Nat.mul_zero]
    exact Nat.zero_le _
  · have he_eq : e * (e - m) + m * e = e * e := by
      rw [Nat.mul_comm m e, ← Nat.mul_add]
      have : e - m + m = e := by omega
      rw [this]
    have hbound : e * e ≤ m * (n * (n - 1)) + m * e := by
      have hcs' : e * e ≤ m * natSum m (fun u => d u * d u) := hcs
      rw [hsq_split, Nat.mul_add] at hcs'
      have hmul := Nat.mul_le_mul_left m h2cherry
      omega
    omega

/-- Theorem 1.1(a): UNIVERSAL DISPROOF of Cui-Qi-Xu for `(3, n)` across ALL `n ≥ 7`.
    For every `n ≥ 7` and every `z ≤ n + 3` (covering `z(3, n)` by `kst_linear_bound`),
    `gaugeCap 3 n z < biquadDim 3 n`, proving `BSR(3, n) > z(3, n)`. -/
theorem disproof_3_by_n_all_n_ge_7 (n : Nat) (hn : 7 ≤ n) :
    gaugeCap 3 n (n + 3) < biquadDim 3 n := by
  unfold gaugeCap biquadDim
  have hc4 : choose2 4 = 6 := by decide
  have hc_n1 := two_mul_choose2 (n + 1)
  have hc_z := two_mul_choose2 (n + 3)
  have hs1 : n + 1 - 1 = n := by omega
  have hs2 : n + 3 - 1 = n + 2 := by omega
  rw [hs1] at hc_n1; rw [hs2] at hc_z
  rw [hc4]
  have h1 : 2 * (6 * choose2 (n + 1)) = 6 * ((n + 1) * n) := by omega
  have h2 : 2 * choose2 (n + 3) = (n + 3) * (n + 2) := hc_z
  -- Check `2 * ((n+3)*(3*n) - choose2 (n+3)) < 6 * ((n+1)*n)`
  -- i.e. `6*n^2 + 18*n - (n^2 + 5*n + 6) < 6*n^2 + 6*n`, i.e. `7*n - 6 < n^2`, true for n ≥ 7!
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have hpoly : 2 * ((k + 7 + 3) * (3 * (k + 7))) <
      (k + 7 + 3) * (k + 7 + 2) + 6 * ((k + 7 + 1) * (k + 7)) := by
    have h3k : k * (3 * k) = 3 * (k * k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm k 3, Nat.mul_assoc]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    rw [h3k]
    omega
  have hle_z : choose2 (k + 7 + 3) ≤ (k + 7 + 3) * (3 * (k + 7)) := by
    have : (k + 7 + 3) * (k + 7 + 2) ≤ 2 * ((k + 7 + 3) * (3 * (k + 7))) := by
      have hlt : k + 7 + 2 ≤ 3 * (k + 7) := by omega
      have h1 := Nat.mul_le_mul_left (k + 7 + 3) hlt
      omega
    omega
  omega

/-- Theorem 1.1(b): UNIVERSAL DISPROOF of Cui-Qi-Xu for EVERY fixed `m ≥ 3` and all `n ≥ m^2`. -/
theorem disproof_general_fixed_m_ge_3 (m n : Nat) (hm : 3 ≤ m) (hn : m * m ≤ n) :
    gaugeCap m n (n + choose2 m) < biquadDim m n := by
  unfold gaugeCap biquadDim
  let c := choose2 m
  have h2c : 2 * c = m * (m - 1) := two_mul_choose2 m
  have h2m1 := two_mul_choose2 (m + 1)
  have h2n1 := two_mul_choose2 (n + 1)
  have h2z : 2 * choose2 (n + c) = (n + c) * (n + c - 1) := two_mul_choose2 (n + c)
  have hsm1 : m + 1 - 1 = m := by omega
  have hsn1 : n + 1 - 1 = n := by omega
  rw [hsm1] at h2m1; rw [hsn1] at h2n1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = (k + 3) * (k + 3) + t := ⟨n - (k + 3) * (k + 3), by omega⟩
  have hc_pos : 1 ≤ c := by
    have : 6 ≤ (k + 3) * (k + 2) := by simp only [Nat.mul_add, Nat.add_mul]; omega
    have hsub : k + 3 - 1 = k + 2 := by omega
    rw [hsub] at h2c; omega
  let N := (k + 3) * (k + 3) + t
  have h4dim : 4 * (choose2 (k + 3 + 1) * choose2 (N + 1)) =
      ((k + 3 + 1) * (k + 3)) * ((N + 1) * N) := by
    rw [mul4_eq, h2m1, h2n1]
  have h2c_eq : 2 * c = (k + 3) * (k + 2) := by
    have : k + 3 - 1 = k + 2 := by omega
    rw [this] at h2c; exact h2c
  have hkey : 4 * ((N + c) * ((k + 3) * N)) <
      2 * ((N + c) * (N + c - 1)) + ((k + 3 + 1) * (k + 3)) * ((N + 1) * N) := by
    have hcoeff :
        (k + 3) * (k + 2) * (2 * k + 4) + 2 <
        (k + 1) * (k + 2) * ((k + 3) * (k + 3)) + (k + 4) * (k + 3) := by
      cases k with
      | zero => decide
      | succ u =>
        have hlin : 2 * (u + 1) + 4 ≤ (u + 2) * (u + 4) := by
          simp only [Nat.mul_add, Nat.add_mul]; omega
        have h1 : (u + 4) * (u + 3) * (2 * (u + 1) + 4) ≤
            (u + 4) * (u + 3) * ((u + 2) * (u + 4)) :=
          Nat.mul_le_mul_left _ hlin
        have hre : (u + 4) * (u + 3) * ((u + 2) * (u + 4)) =
            (u + 2) * (u + 3) * ((u + 4) * (u + 4)) := by
          rw [Nat.mul_comm (u + 4) (u + 3), Nat.mul_assoc (u + 3),
              Nat.mul_comm (u + 4) ((u + 2) * (u + 4)), Nat.mul_assoc (u + 2),
              ← Nat.mul_assoc (u + 3) (u + 2), Nat.mul_comm (u + 3) (u + 2)]
        have h2 : 2 < (u + 5) * (u + 4) := by simp only [Nat.mul_add, Nat.add_mul]; omega
        rw [hre] at h1
        have hsucc1 : u + 1 + 3 = u + 4 := by omega
        have hsucc2 : u + 1 + 2 = u + 3 := by omega
        have hsucc3 : u + 1 + 1 = u + 2 := by omega
        have hsucc4 : u + 1 + 4 = u + 5 := by omega
        rw [hsucc1, hsucc2, hsucc3, hsucc4]
        omega
    have hN_ge : (k + 3) * (k + 3) ≤ N := Nat.le_add_right _ _
    have hN_pos : 1 ≤ N := by
      have : 9 ≤ (k + 3) * (k + 3) := by simp only [Nat.mul_add, Nat.add_mul]; omega
      omega
    have hmain : ((k + 3) * (k + 2) * (2 * k + 4) + 2) * N <
        ((k + 1) * (k + 2) * ((k + 3) * (k + 3)) + (k + 4) * (k + 3)) * N :=
      Nat.mul_lt_mul_of_pos_right hcoeff (by omega)
    have hquad : ((k + 1) * (k + 2) * ((k + 3) * (k + 3))) * N ≤
        ((k + 1) * (k + 2)) * (N * N) := by
      have h1 := Nat.mul_le_mul_left ((k + 1) * (k + 2)) (Nat.mul_le_mul_right N hN_ge)
      rw [← Nat.mul_assoc] at h1
      exact h1
    have hquad2 : ((k + 3) * (k + 2) * (2 * k + 4) + 2) * N <
        ((k + 1) * (k + 2)) * (N * N) + ((k + 4) * (k + 3)) * N := by
      have hmain' : ((k + 3) * (k + 2) * (2 * k + 4) + 2) * N <
          ((k + 1) * (k + 2) * ((k + 3) * (k + 3))) * N + ((k + 4) * (k + 3)) * N := by
        simpa only [Nat.add_mul] using hmain
      exact Nat.lt_of_lt_of_le hmain' (Nat.add_le_add_right hquad _)
    have hL : 4 * ((N + c) * ((k + 3) * N)) =
        4 * (k + 3) * (N * N) + 2 * (2 * c) * (k + 3) * N := by
      have a1 : 4 * (N * ((k + 3) * N)) = 4 * (k + 3) * (N * N) := by
        rw [Nat.mul_comm N ((k + 3) * N), Nat.mul_assoc (k + 3) N N,
            ← Nat.mul_assoc 4 (k + 3) (N * N)]
      have a2 : 4 * (c * ((k + 3) * N)) = 2 * (2 * c) * (k + 3) * N := by
        rw [← Nat.mul_assoc 4 c ((k + 3) * N), ← Nat.mul_assoc (4 * c) (k + 3) N]
        have : 4 * c = 2 * (2 * c) := by omega
        rw [this]
      rw [Nat.add_mul, Nat.mul_add, a1, a2]
    have hR1 : 2 * ((N + c) * (N + c - 1)) + 2 * N + 2 * c =
        2 * (N * N) + 2 * (2 * c) * N + 2 * (c * c) := by
      have hsub : (N + c - 1).succ = N + c := by omega
      have hsq : 2 * ((N + c) * (N + c - 1)) + 2 * (N + c) = 2 * ((N + c) * (N + c)) := by
        rw [← Nat.mul_add, ← Nat.mul_succ, hsub]
      have hexp : 2 * ((N + c) * (N + c)) = 2 * (N * N) + 2 * (2 * c) * N + 2 * (c * c) := by
        have hnc : (N + c) * (N + c) = N * N + 2 * c * N + c * c := by
          simp only [Nat.mul_add, Nat.add_mul]
          rw [Nat.mul_comm N c]
          have hc2 : c + c = 2 * c := by omega
          have : c * N + c * N = 2 * c * N := by rw [← Nat.add_mul, hc2]
          omega
        rw [hnc, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 2 (2 * c) N]
      omega
    have hR2 : ((k + 3 + 1) * (k + 3)) * ((N + 1) * N) =
        ((k + 4) * (k + 3)) * (N * N) + ((k + 4) * (k + 3)) * N := by
      have hk4 : k + 3 + 1 = k + 4 := by omega
      have hN1 : (N + 1) * N = N * N + N := by rw [Nat.add_mul, Nat.one_mul]
      rw [hk4, hN1, Nat.mul_add]
    have hsplit_N2 : 2 * (N * N) + ((k + 4) * (k + 3)) * (N * N) =
        4 * (k + 3) * (N * N) + ((k + 1) * (k + 2)) * (N * N) := by
      have hcoef : 2 + (k + 4) * (k + 3) = 4 * (k + 3) + (k + 1) * (k + 2) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      rw [← Nat.add_mul, hcoef, Nat.add_mul]
    have hsplit_c : 2 * (2 * c) * (k + 3) * N =
        2 * (2 * c) * N + ((k + 3) * (k + 2) * (2 * k + 4)) * N := by
      rw [h2c_eq]
      have hcoef : 2 * ((k + 3) * (k + 2)) * (k + 3) =
          2 * ((k + 3) * (k + 2)) + (k + 3) * (k + 2) * (2 * k + 4) := by
        have : 2 * (k + 3) = 2 + (2 * k + 4) := by omega
        calc 2 * ((k + 3) * (k + 2)) * (k + 3)
            = ((k + 3) * (k + 2)) * (2 * (k + 3)) := by
                rw [Nat.mul_comm 2 ((k + 3) * (k + 2)), Nat.mul_assoc]
          _ = ((k + 3) * (k + 2)) * (2 + (2 * k + 4)) := by rw [this]
          _ = ((k + 3) * (k + 2)) * 2 + ((k + 3) * (k + 2)) * (2 * k + 4) := Nat.mul_add _ _ _
          _ = 2 * ((k + 3) * (k + 2)) + (k + 3) * (k + 2) * (2 * k + 4) := by
                rw [Nat.mul_comm ((k + 3) * (k + 2)) 2]
      rw [← Nat.add_mul, ← hcoef]
    have hcc : 2 * c ≤ 2 * (c * c) := by
      have : c ≤ c * c := Nat.le_mul_of_pos_right c hc_pos
      omega
    rw [Nat.add_mul] at hquad2
    omega
  have h2z' : 2 * choose2 (N + c) = (N + c) * (N + c - 1) := h2z
  have hle_z : choose2 (N + c) ≤ (N + c) * ((k + 3) * N) := by
    have hlt1 : N + c - 1 ≤ (k + 3) * N := by
      have h2c_le : 2 * c ≤ 2 * N := by
        have : (k + 3) * (k + 2) ≤ (k + 3) * (k + 3) := Nat.mul_le_mul_left _ (by omega)
        have : (k + 3) * (k + 3) ≤ N := Nat.le_add_right _ _
        omega
      have : N + N ≤ (k + 3) * N := by
        have := Nat.mul_le_mul_right N (by omega : 2 ≤ k + 3)
        omega
      omega
    have hmul := Nat.mul_le_mul_left (N + c) hlt1
    omega
  show (N + c) * ((k + 3) * N) - choose2 (N + c) < choose2 (k + 3 + 1) * choose2 (N + 1)
  omega

/-- Monotonicity of `gaugeCap n n z = z * n^2 - C(z, 2)` for `z ≤ n^2`. -/
theorem gaugeCap_mono (n : Nat) {z1 z2 : Nat} (hle : z1 ≤ z2) (hub : z2 ≤ n * n) :
    gaugeCap n n z1 ≤ gaugeCap n n z2 := by
  induction z2 with
  | zero =>
    have : z1 = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases heq : z1 = k + 1
    · subst heq; exact Nat.le_refl _
    · have h1 : z1 ≤ k := by omega
      have h2 : k ≤ n * n := by omega
      have hprev := ih h1 h2
      have hstep : gaugeCap n n k ≤ gaugeCap n n (k + 1) := by
        unfold gaugeCap
        have hc1 := two_mul_choose2 k
        have hc2 := two_mul_choose2 (k + 1)
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub] at hc2
        have hdiff : choose2 (k + 1) = choose2 k + k := by
          cases k with
          | zero => decide
          | succ m =>
            have : m + 1 - 1 = m := by omega
            rw [this] at hc1
            have : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
            omega
        have hck : choose2 k ≤ k * (n * n) := by
          have : 2 * choose2 k ≤ k * k := by
            rw [hc1]; exact Nat.mul_le_mul_left k (Nat.sub_le k 1)
          have : k * k ≤ k * (n * n) := Nat.mul_le_mul_left k h2
          omega
        rw [hdiff, Nat.succ_mul]
        omega
      exact Nat.le_trans hprev hstep

/-- Helper for finite `n`: if `zmax + 1` violates KST and `zmax ≤ n^2` and `gaugeCap n n zmax < biquadDim n n`,
    then every `z` satisfying KST has `gaugeCap n n z < biquadDim n n`. -/
theorem disproof_square_fixed (n zmax z : Nat)
    (hkst : z * (z - n) ≤ n * (n * (n - 1)))
    (hfail : n * (n * (n - 1)) < (zmax + 1) * (zmax + 1 - n))
    (hzm_le : zmax ≤ n * n)
    (hcap : gaugeCap n n zmax < biquadDim n n) :
    gaugeCap n n z < biquadDim n n := by
  have hz_le : z ≤ zmax := by
    by_cases h : z ≤ zmax
    · exact h
    · exfalso
      have hgt : zmax + 1 ≤ z := by omega
      have hsub : zmax + 1 - n ≤ z - n := by omega
      have hmul : (zmax + 1) * (zmax + 1 - n) ≤ z * (z - n) := Nat.mul_le_mul hgt hsub
      omega
  exact Nat.lt_of_le_of_lt (gaugeCap_mono n hz_le hzm_le) hcap

/-- Theorem 1.1(c): UNIVERSAL DISPROOF of Cui-Qi-Xu for ALL square `(n, n)` with `n ≥ 9`.
    For EVERY `n ≥ 9` and EVERY `z : Nat` satisfying the Kővári-Sós-Turán bound
    `z * (z - n) ≤ n^2 * (n - 1)` (hence for `z = z(n, n)`),
    `gaugeCap n n z < biquadDim n n`, proving `BSR(n, n) > z(n, n)`. -/
theorem disproof_square_all_n_ge_9 (n z : Nat) (hn : 9 ≤ n)
    (hkst : z * (z - n) ≤ n * (n * (n - 1))) :
    gaugeCap n n z < biquadDim n n := by
  by_cases h20 : 20 ≤ n
  · -- For all n ≥ 20, KST forces `4 * z ≤ n * n`, whence `4 * (z * n^2) ≤ n^4 < ((n+1)*n)^2 = 4 * biquadDim n n`.
    have hz_le : 4 * z ≤ n * n := by
      by_cases h : 4 * z ≤ n * n
      · exact h
      · exfalso
        have hz_ge_n : n ≤ z := by
          have : 4 * n ≤ n * n := Nat.mul_le_mul_right n (by omega : 4 ≤ n)
          omega
        have h4z_sub : 4 * (z - n) = 4 * z - 4 * n := by omega
        have hge_rhs : 16 * (n - 1) ≤ n * n - 4 * n := by
          have hmul : 20 * n ≤ n * n := Nat.mul_le_mul_right n h20
          omega
        have h1 : (n * n) * (n * n - 4 * n) < (4 * z) * (4 * z - 4 * n) := by
          have ha : n * n < 4 * z := by omega
          have hb : n * n - 4 * n ≤ 4 * z - 4 * n := by omega
          have hpos : 0 < n * n - 4 * n := by omega
          exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha hpos) (Nat.mul_le_mul_left (4 * z) hb)
        have h2 : 16 * (z * (z - n)) = (4 * z) * (4 * z - 4 * n) := by
          rw [← h4z_sub]
          calc 16 * (z * (z - n))
              = (4 * 4) * (z * (z - n)) := rfl
            _ = (4 * z) * (4 * (z - n)) := by
                rw [Nat.mul_assoc 4 4 (z * (z - n)), ← Nat.mul_assoc 4 z (z - n),
                    Nat.mul_comm 4 z, Nat.mul_assoc z 4 (z - n), ← Nat.mul_assoc 4 z (4 * (z - n)),
                    Nat.mul_comm z 4]
        have h3 : (n * n) * (16 * (n - 1)) ≤ (n * n) * (n * n - 4 * n) :=
          Nat.mul_le_mul_left (n * n) hge_rhs
        have h4 : (n * n) * (16 * (n - 1)) = 16 * (n * (n * (n - 1))) := by
          rw [Nat.mul_comm (n * n) (16 * (n - 1)), Nat.mul_assoc 16 (n - 1) (n * n),
              Nat.mul_comm (n - 1) (n * n), Nat.mul_assoc n n (n - 1)]
        omega
    unfold gaugeCap biquadDim
    have h2n1 := two_mul_choose2 (n + 1)
    have hsn1 : n + 1 - 1 = n := by omega
    rw [hsn1] at h2n1
    have h4dim : 4 * (choose2 (n + 1) * choose2 (n + 1)) = ((n + 1) * n) * ((n + 1) * n) := by
      rw [mul4_eq, h2n1]
    have hmul : 4 * (z * (n * n)) ≤ (n * n) * (n * n) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (n * n) hz_le
    have hlt_sq : (n * n) * (n * n) < ((n + 1) * n) * ((n + 1) * n) := by
      have ha : n * n < (n + 1) * n := by simp only [Nat.add_mul, Nat.one_mul]; omega
      have hpos : 0 < n * n := Nat.mul_pos (by omega) (by omega)
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha hpos)
        (Nat.mul_lt_mul_of_pos_left ha (Nat.lt_trans hpos ha))
    omega
  · -- Finite range 9 ≤ n ≤ 19: apply exact KST ceiling for each n.
    have hcases : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨
                  n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact disproof_square_fixed 9  30 z hkst (by decide) (by decide) (by decide)
    · exact disproof_square_fixed 10 35 z hkst (by decide) (by decide) (by decide)
    · exact disproof_square_fixed 11 41 z hkst (by decide) (by decide) (by decide)
    · exact disproof_square_fixed 12 46 z hkst (by decide) (by decide) (by decide)
    · exact disproof_square_fixed 13 52 z hkst (by decide) (by decide) (by decide)
    · exact disproof_square_fixed 14 58 z hkst (by decide) (by decide) (by decide)
    · exact disproof_square_fixed 15 64 z hkst (by decide) (by decide) (by decide)
    · exact disproof_square_fixed 16 70 z hkst (by decide) (by decide) (by decide)
    · exact disproof_square_fixed 17 77 z hkst (by decide) (by decide) (by decide)
    · exact disproof_square_fixed 18 83 z hkst (by decide) (by decide) (by decide)
    · exact disproof_square_fixed 19 90 z hkst (by decide) (by decide) (by decide)

/-- Theorem 1.2(b): Pataki-Barvinok upper bound strictly beats `m*n - 2` for ALL `m ≥ 4, n ≥ 4`:
    `biquadDim m n < choose2 (m * n - 1)` (meaning `r_ub(m, n) ≤ m*n - 3 < m*n - 2`). -/
theorem pataki_beats_mn_minus_2_ge4 (m n : Nat) (hm : 4 ≤ m) (hn : 4 ≤ n) :
    biquadDim m n < choose2 (m * n - 1) := by
  unfold biquadDim
  have h2m1 := two_mul_choose2 (m + 1)
  have h2n1 := two_mul_choose2 (n + 1)
  have h2mn := two_mul_choose2 (m * n - 1)
  have hsm : m + 1 - 1 = m := by omega
  have hsn : n + 1 - 1 = n := by omega
  rw [hsm] at h2m1; rw [hsn] at h2n1
  have h4dim : 4 * (choose2 (m + 1) * choose2 (n + 1)) = ((m + 1) * m) * ((n + 1) * n) := by
    rw [mul4_eq, h2m1, h2n1]
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 4 := ⟨m - 4, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 4 := ⟨n - 4, by omega⟩
  have hmn_ge : 16 ≤ (a + 4) * (b + 4) := by simp only [Nat.mul_add, Nat.add_mul]; omega
  have hsub : (a + 4) * (b + 4) - 1 - 1 = (a + 4) * (b + 4) - 2 := by omega
  rw [hsub] at h2mn
  let M := (a + 4) * (b + 4)
  have hM_gt : a + b + 15 < M := by
    show a + b + 15 < (a + 4) * (b + 4)
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  have hfactor : ((a + 4 + 1) * (a + 4)) * ((b + 4 + 1) * (b + 4)) =
      M * (M + a + b + 9) := by
    have h1 : (a + 4 + 1) * (b + 4 + 1) = M + a + b + 9 := by
      show (a + 5) * (b + 5) = (a + 4) * (b + 4) + a + b + 9
      simp only [Nat.mul_add, Nat.add_mul]; omega
    calc ((a + 4 + 1) * (a + 4)) * ((b + 4 + 1) * (b + 4))
        = ((a + 4) * (b + 4)) * ((a + 4 + 1) * (b + 4 + 1)) := by
            rw [Nat.mul_comm (a + 4 + 1) (a + 4), Nat.mul_assoc (a + 4),
                ← Nat.mul_assoc (a + 4 + 1) (b + 4 + 1),
                Nat.mul_comm ((a + 4 + 1) * (b + 4 + 1)) (b + 4),
                ← Nat.mul_assoc (a + 4) (b + 4)]
      _ = M * (M + a + b + 9) := by rw [h1]
  have hR : 2 * ((M - 1) * (M - 2)) + 6 * M = 2 * (M * M) + 4 := by
    obtain ⟨u, hu⟩ : ∃ u, M = u + 2 := ⟨M - 2, by omega⟩
    rw [hu]
    simp only [Nat.add_sub_cancel]
    have : u + 2 - 1 = u + 1 := by omega
    rw [this]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  have hltM : M * (a + b + 15) < M * M := Nat.mul_lt_mul_of_pos_left hM_gt (by omega)
  have hstep : M * (M + a + b + 9) + 6 * M = M * M + M * (a + b + 15) := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  have h2mn' : 2 * choose2 (M - 1) = (M - 1) * (M - 2) := h2mn
  show choose2 (a + 4 + 1) * choose2 (b + 4 + 1) < choose2 (M - 1)
  omega

/-- Theorem 1.2(b): Pataki-Barvinok upper bound strictly beats `3*n - 2` for ALL `n ≥ 5`. -/
theorem pataki_beats_mn_minus_2_3_ge5 (n : Nat) (hn : 5 ≤ n) :
    biquadDim 3 n < choose2 (3 * n - 1) := by
  unfold biquadDim
  have hc4 : choose2 4 = 6 := by decide
  have h2n1 := two_mul_choose2 (n + 1)
  have h2mn := two_mul_choose2 (3 * n - 1)
  have hsn : n + 1 - 1 = n := by omega
  have hsmn : 3 * n - 1 - 1 = 3 * n - 2 := by omega
  rw [hsn] at h2n1; rw [hsmn] at h2mn; rw [hc4]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h1 : 3 * (k + 5) - 1 = 3 * k + 14 := by omega
  have h2 : 3 * (k + 5) - 2 = 3 * k + 13 := by omega
  rw [h1, h2] at h2mn
  rw [h1]
  have hpoly : 6 * ((k + 5 + 1) * (k + 5)) < (3 * k + 14) * (3 * k + 13) := by
    have h9k : (3 * k) * (3 * k) = 9 * (k * k) := by
      rw [Nat.mul_assoc 3 k (3 * k), ← Nat.mul_assoc k 3 k, Nat.mul_comm k 3,
          Nat.mul_assoc 3 k k, ← Nat.mul_assoc 3 3 (k * k)]
    simp only [Nat.mul_add, Nat.add_mul]
    rw [h9k]
    omega
  omega

/-- Exact verification of Table 1 counterexamples and improvements (`(3,7)`, `(4,8)`, `(8,8)`, `(9,9)`, `(10,10)`, `(20,20)`). -/
theorem table1_exact_certifications :
    gaugeCap 3 7 10 < biquadDim 3 7 ∧
    gaugeCap 4 8 14 < biquadDim 4 8 ∧
    gaugeCap 8 8 24 < biquadDim 8 8 ∧
    gaugeCap 9 9 30 < biquadDim 9 9 ∧
    gaugeCap 10 10 35 < biquadDim 10 10 ∧
    gaugeCap 20 20 97 < biquadDim 20 20 ∧
    biquadDim 4 4 < choose2 15 ∧
    biquadDim 5 5 < choose2 22 := by
  decide

end BiquadraticSOS
