import Erdos1082.Config
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace Erdos1082

/-- A point set in `ℝ²` has no three collinear points. -/
def NonTrilinear (S : Set R2) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ s ∈ S, p ≠ q → p ≠ s → q ≠ s → ¬ Collinear ℝ ({p, q, s} : Set R2)

/-- Three collinear points in `ℝ²` have vanishing 2×2 cross-product determinant. -/
lemma collinear_det_zero {p q s : R2} (h : Collinear ℝ ({p, q, s} : Set R2)) :
    (q.ofLp 0 - p.ofLp 0) * (s.ofLp 1 - p.ofLp 1) -
      (q.ofLp 1 - p.ofLp 1) * (s.ofLp 0 - p.ofLp 0) = 0 := by
  rcases (collinear_iff_exists_forall_eq_smul_vadd _).mp h with ⟨p₀, v, hv⟩
  rcases hv p (by simp) with ⟨a, ha⟩
  rcases hv q (by simp) with ⟨b, hb⟩
  rcases hv s (by simp) with ⟨c, hc⟩
  have hp0 : p.ofLp 0 = a * v.ofLp 0 + p₀.ofLp 0 := by rw [ha]; rfl
  have hp1 : p.ofLp 1 = a * v.ofLp 1 + p₀.ofLp 1 := by rw [ha]; rfl
  have hq0 : q.ofLp 0 = b * v.ofLp 0 + p₀.ofLp 0 := by rw [hb]; rfl
  have hq1 : q.ofLp 1 = b * v.ofLp 1 + p₀.ofLp 1 := by rw [hb]; rfl
  have hs0 : s.ofLp 0 = c * v.ofLp 0 + p₀.ofLp 0 := by rw [hc]; rfl
  have hs1 : s.ofLp 1 = c * v.ofLp 1 + p₀.ofLp 1 := by rw [hc]; rfl
  rw [hp0, hp1, hq0, hq1, hs0, hs1]
  ring

/-- Polar chord determinant identity for two points on circle `R` and one point on circle `ρ`. -/
lemma det_polar_two_one (R ρ θ₁ θ₂ φ : ℝ) :
    (R * Real.cos θ₂ - R * Real.cos θ₁) * (ρ * Real.sin φ - R * Real.sin θ₁) -
      (R * Real.sin θ₂ - R * Real.sin θ₁) * (ρ * Real.cos φ - R * Real.cos θ₁) =
    -2 * R * Real.sin ((θ₂ - θ₁) / 2) *
      (ρ * Real.cos (φ - (θ₁ + θ₂) / 2) - R * Real.cos ((θ₂ - θ₁) / 2)) := by
  set u := (θ₁ + θ₂) / 2
  set d := (θ₂ - θ₁) / 2
  set w := φ - u
  have h1 : θ₁ = u - d := by dsimp only [u, d]; ring
  have h2 : θ₂ = u + d := by dsimp only [u, d]; ring
  have h3 : φ = u + w := by dsimp only [u, w]; ring
  rw [h1, h2, h3]
  have hsc : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
  simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  linear_combination
    (-2 * R * ρ * Real.sin d * Real.cos w + 2 * R ^ 2 * Real.sin d * Real.cos d) * hsc

/-- For three points on the same circle of radius `R`, the determinant factors into three sines. -/
lemma det_polar_three_same (R θ₁ θ₂ φ : ℝ) :
    (R * Real.cos θ₂ - R * Real.cos θ₁) * (R * Real.sin φ - R * Real.sin θ₁) -
      (R * Real.sin θ₂ - R * Real.sin θ₁) * (R * Real.cos φ - R * Real.cos θ₁) =
    4 * R ^ 2 * Real.sin ((θ₂ - θ₁) / 2) * Real.sin ((φ - θ₁) / 2) * Real.sin ((φ - θ₂) / 2) := by
  rw [det_polar_two_one]
  set a := (φ - θ₁) / 2
  set b := (φ - θ₂) / 2
  have h1 : φ - (θ₁ + θ₂) / 2 = a + b := by dsimp only [a, b]; ring
  have h2 : (θ₂ - θ₁) / 2 = a - b := by dsimp only [a, b]; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

/-- Distinct indices `i ≠ j` in `Fin (k t)` satisfy `sin((j - i) * α t) ≠ 0`. -/
lemma sin_sub_α_ne_zero (t : ℕ) {i j : Fin (k t)} (hij : i ≠ j) :
    Real.sin (((j : ℝ) - (i : ℝ)) * α t) ≠ 0 := by
  intro h0
  rcases Real.sin_eq_zero_iff.mp h0 with ⟨m, hm⟩
  have hk_ne : (k t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k_pos t).ne'
  have hmk : (m : ℝ) * (k t : ℝ) = (j : ℝ) - (i : ℝ) := by
    have hα : ((j : ℝ) - (i : ℝ)) * α t = (((j : ℝ) - (i : ℝ)) / (k t : ℝ)) * Real.pi := by
      unfold α k; push_cast; ring
    have hpi : (m : ℝ) * Real.pi = (((j : ℝ) - (i : ℝ)) / (k t : ℝ)) * Real.pi := by linarith
    have hm' : (m : ℝ) = ((j : ℝ) - (i : ℝ)) / (k t : ℝ) :=
      mul_right_cancel₀ Real.pi_pos.ne' hpi
    field_simp [hk_ne] at hm'
    linarith
  have hmkZ : m * (k t : ℤ) = (j : ℤ) - (i : ℤ) := by exact_mod_cast hmk
  have hi : (i : ℤ) < k t := by exact_mod_cast i.isLt
  have hj : (j : ℤ) < k t := by exact_mod_cast j.isLt
  have hi0 : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg _
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
  have hkpos : (0 : ℤ) < (k t : ℤ) := by exact_mod_cast k_pos t
  have hm0 : m = 0 := by nlinarith
  subst hm0
  have heq : (i : ℕ) = (j : ℕ) := by omega
  exact hij (Fin.ext heq)

/-- If `cos(m * α t) = 0` for `m : ℤ`, then `m` is even. -/
lemma cos_int_mul_α_eq_zero_even (t : ℕ) (m : ℤ) (h : Real.cos ((m : ℝ) * α t) = 0) :
    (2 : ℤ) ∣ m := by
  have hsin : Real.sin ((m : ℝ) * α t - Real.pi / 2) = 0 := by
    rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, h]; ring
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨q, hq⟩
  have hk_ne : (k t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k_pos t).ne'
  have harg : (m : ℝ) * α t - Real.pi / 2 =
      (((m : ℝ) - (2 ^ (t + 1) : ℝ)) / (k t : ℝ)) * Real.pi := by
    unfold α k
    push_cast
    have hpow : (2 : ℝ) ^ (t + 2) = 2 * (2 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
    rw [hpow]
    field_simp
  have hpi : (q : ℝ) * Real.pi = (((m : ℝ) - (2 ^ (t + 1) : ℝ)) / (k t : ℝ)) * Real.pi := by
    linarith
  have hq' : (q : ℝ) = ((m : ℝ) - (2 ^ (t + 1) : ℝ)) / (k t : ℝ) :=
    mul_right_cancel₀ Real.pi_pos.ne' hpi
  have hqk : (q : ℝ) * (k t : ℝ) = (m : ℝ) - (2 ^ (t + 1) : ℝ) := by
    field_simp [hk_ne] at hq'; linarith
  have hqkZ : q * (2 ^ (t + 2) : ℤ) = m - (2 ^ (t + 1) : ℤ) := by
    unfold k at hqk; exact_mod_cast hqk
  have hd1 : (2 : ℤ) ∣ (2 ^ (t + 2) : ℤ) := dvd_pow_self 2 (by omega)
  have hd2 : (2 : ℤ) ∣ (2 ^ (t + 1) : ℤ) := dvd_pow_self 2 (by omega)
  have hm_eq : m = q * (2 ^ (t + 2) : ℤ) + (2 ^ (t + 1) : ℤ) := by linarith
  rw [hm_eq]
  exact dvd_add (dvd_mul_of_dvd_right hd1 q) hd2

private lemma not_collinear_three_outer (t : ℕ) {i j l : Fin (k t)}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ¬ Collinear ℝ ({outerPt t i, outerPt t j, outerPt t l} : Set R2) := by
  intro hcol
  have hdet := collinear_det_zero hcol
  simp only [outerPt, pt_apply_zero, pt_apply_one] at hdet
  have hpol := det_polar_three_same 1 (2 * (i : ℝ) * α t) (2 * (j : ℝ) * α t) (2 * (l : ℝ) * α t)
  simp only [one_mul] at hpol
  rw [hdet] at hpol
  have ha : (2 * (j : ℝ) * α t - 2 * (i : ℝ) * α t) / 2 = ((j : ℝ) - (i : ℝ)) * α t := by ring
  have hb : (2 * (l : ℝ) * α t - 2 * (i : ℝ) * α t) / 2 = ((l : ℝ) - (i : ℝ)) * α t := by ring
  have hc : (2 * (l : ℝ) * α t - 2 * (j : ℝ) * α t) / 2 = ((l : ℝ) - (j : ℝ)) * α t := by ring
  rw [ha, hb, hc] at hpol
  have h1 := sin_sub_α_ne_zero t hij
  have h2 := sin_sub_α_ne_zero t hil
  have h3 := sin_sub_α_ne_zero t hjl
  have hne : 4 * (1 : ℝ) ^ 2 * Real.sin (((j : ℝ) - (i : ℝ)) * α t) *
      Real.sin (((l : ℝ) - (i : ℝ)) * α t) * Real.sin (((l : ℝ) - (j : ℝ)) * α t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) h3
  exact hne hpol.symm

private lemma not_collinear_three_inner (t : ℕ) {i j l : Fin (k t)}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ¬ Collinear ℝ ({innerPt t i, innerPt t j, innerPt t l} : Set R2) := by
  intro hcol
  have hdet := collinear_det_zero hcol
  simp only [innerPt, pt_apply_zero, pt_apply_one] at hdet
  have hpol := det_polar_three_same (r t)
    ((2 * (i : ℝ) + 1) * α t) ((2 * (j : ℝ) + 1) * α t) ((2 * (l : ℝ) + 1) * α t)
  rw [hdet] at hpol
  have ha : ((2 * (j : ℝ) + 1) * α t - (2 * (i : ℝ) + 1) * α t) / 2 = ((j : ℝ) - (i : ℝ)) * α t := by ring
  have hb : ((2 * (l : ℝ) + 1) * α t - (2 * (i : ℝ) + 1) * α t) / 2 = ((l : ℝ) - (i : ℝ)) * α t := by ring
  have hc : ((2 * (l : ℝ) + 1) * α t - (2 * (j : ℝ) + 1) * α t) / 2 = ((l : ℝ) - (j : ℝ)) * α t := by ring
  rw [ha, hb, hc] at hpol
  have h1 := sin_sub_α_ne_zero t hij
  have h2 := sin_sub_α_ne_zero t hil
  have h3 := sin_sub_α_ne_zero t hjl
  have hr2 : 4 * r t ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (r_pos t).ne')
  have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero hr2 h1) h2) h3
  exact hne hpol.symm

private lemma not_collinear_two_outer_one_inner (t : ℕ) {i j l : Fin (k t)} (hij : i ≠ j) :
    ¬ Collinear ℝ ({outerPt t i, outerPt t j, innerPt t l} : Set R2) := by
  intro hcol
  have hdet := collinear_det_zero hcol
  simp only [outerPt, innerPt, pt_apply_zero, pt_apply_one] at hdet
  have hpol := det_polar_two_one 1 (r t)
    (2 * (i : ℝ) * α t) (2 * (j : ℝ) * α t) ((2 * (l : ℝ) + 1) * α t)
  simp only [one_mul, mul_one] at hpol
  rw [hdet] at hpol
  set m₁ : ℤ := (j : ℤ) - (i : ℤ)
  set m₂ : ℤ := 2 * (l : ℤ) + 1 - (i : ℤ) - (j : ℤ)
  have hd : (2 * (j : ℝ) * α t - 2 * (i : ℝ) * α t) / 2 = (m₁ : ℝ) * α t := by
    dsimp only [m₁]; push_cast; ring
  have hw : (2 * (l : ℝ) + 1) * α t - (2 * (i : ℝ) * α t + 2 * (j : ℝ) * α t) / 2 =
      (m₂ : ℝ) * α t := by
    dsimp only [m₂]; push_cast; ring
  rw [hd, hw] at hpol
  have hsin_ne : Real.sin ((m₁ : ℝ) * α t) ≠ 0 := by
    simpa [m₁] using sin_sub_α_ne_zero t hij
  have hfac : -2 * Real.sin ((m₁ : ℝ) * α t) ≠ 0 := mul_ne_zero (by norm_num) hsin_ne
  have hlin : r t * Real.cos ((m₂ : ℝ) * α t) - Real.cos ((m₁ : ℝ) * α t) = 0 := by
    rcases mul_eq_zero.mp hpol.symm with hbad | hok
    · exact absurd hbad hfac
    · exact hok
  have hcos_ne : Real.cos ((m₂ : ℝ) * α t) ≠ 0 := by
    intro hc2
    rw [hc2, mul_zero] at hlin
    have hc1 : Real.cos ((m₁ : ℝ) * α t) = 0 := by linarith
    have he1 := cos_int_mul_α_eq_zero_even t m₁ hc1
    have he2 := cos_int_mul_α_eq_zero_even t m₂ hc2
    dsimp only [m₁, m₂] at he1 he2
    omega
  have hr_eq : r t = Real.cos ((m₁ : ℝ) * α t) / Real.cos ((m₂ : ℝ) * α t) :=
    (eq_div_iff hcos_ne).mpr (by linarith)
  exact r_not_mem_adjoin t (hr_eq ▸ div_mem (cos_int_mul_mem t m₁) (cos_int_mul_mem t m₂))

private lemma not_collinear_two_inner_one_outer (t : ℕ) {i j l : Fin (k t)} (hij : i ≠ j) :
    ¬ Collinear ℝ ({innerPt t i, innerPt t j, outerPt t l} : Set R2) := by
  intro hcol
  have hdet := collinear_det_zero hcol
  simp only [outerPt, innerPt, pt_apply_zero, pt_apply_one] at hdet
  have hpol := det_polar_two_one (r t) 1
    ((2 * (i : ℝ) + 1) * α t) ((2 * (j : ℝ) + 1) * α t) (2 * (l : ℝ) * α t)
  simp only [one_mul] at hpol
  rw [hdet] at hpol
  set m₁ : ℤ := (j : ℤ) - (i : ℤ)
  set m₂ : ℤ := 2 * (l : ℤ) - (i : ℤ) - (j : ℤ) - 1
  have hd : ((2 * (j : ℝ) + 1) * α t - (2 * (i : ℝ) + 1) * α t) / 2 = (m₁ : ℝ) * α t := by
    dsimp only [m₁]; push_cast; ring
  have hw : 2 * (l : ℝ) * α t - ((2 * (i : ℝ) + 1) * α t + (2 * (j : ℝ) + 1) * α t) / 2 =
      (m₂ : ℝ) * α t := by
    dsimp only [m₂]; push_cast; ring
  rw [hd, hw] at hpol
  have hsin_ne : Real.sin ((m₁ : ℝ) * α t) ≠ 0 := by
    simpa [m₁] using sin_sub_α_ne_zero t hij
  have hfac : -2 * r t * Real.sin ((m₁ : ℝ) * α t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (r_pos t).ne') hsin_ne
  have hlin : Real.cos ((m₂ : ℝ) * α t) - r t * Real.cos ((m₁ : ℝ) * α t) = 0 := by
    rcases mul_eq_zero.mp hpol.symm with hbad | hok
    · exact absurd hbad hfac
    · exact hok
  have hcos_ne : Real.cos ((m₁ : ℝ) * α t) ≠ 0 := by
    intro hc1
    rw [hc1, mul_zero] at hlin
    have hc2 : Real.cos ((m₂ : ℝ) * α t) = 0 := by linarith
    have he1 := cos_int_mul_α_eq_zero_even t m₁ hc1
    have he2 := cos_int_mul_α_eq_zero_even t m₂ hc2
    dsimp only [m₁, m₂] at he1 he2
    omega
  have hr_eq : r t = Real.cos ((m₂ : ℝ) * α t) / Real.cos ((m₁ : ℝ) * α t) :=
    (eq_div_iff hcos_ne).mpr (by linarith)
  exact r_not_mem_adjoin t (hr_eq ▸ div_mem (cos_int_mul_mem t m₂) (cos_int_mul_mem t m₁))

/-- Main Non-Collinearity Theorem: `A t` has no three collinear points for every `t : ℕ`. -/
theorem A_nonTrilinear (t : ℕ) : NonTrilinear (A t : Set R2) := by
  intro p hp q hq s hs hpq hps hqs
  have hmem : ∀ x ∈ (A t : Set R2), (∃ i : Fin (k t), outerPt t i = x) ∨
      (∃ i : Fin (k t), innerPt t i = x) := by
    intro x hx
    rw [Finset.mem_coe, A, Finset.mem_union] at hx
    rcases hx with ho | hi
    · left; rcases Finset.mem_image.mp ho with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    · right; rcases Finset.mem_image.mp hi with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hperm1 : ∀ a b c : R2, ({a, b, c} : Set R2) = {a, c, b} := by
    intro a b c; ext x; simp [or_comm]
  have hperm2 : ∀ a b c : R2, ({a, b, c} : Set R2) = {b, c, a} := by
    intro a b c; ext x; simp [or_comm, or_left_comm]
  rcases hmem p hp with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases hmem q hq with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases hmem s hs with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact not_collinear_three_outer t (fun h => hpq (congrArg _ h))
      (fun h => hps (congrArg _ h)) (fun h => hqs (congrArg _ h))
  · exact not_collinear_two_outer_one_inner t (fun h => hpq (congrArg _ h))
  · rw [hperm1]; exact not_collinear_two_outer_one_inner t (fun h => hps (congrArg _ h))
  · rw [hperm2]; exact not_collinear_two_inner_one_outer t (fun h => hqs (congrArg _ h))
  · rw [hperm2]; exact not_collinear_two_outer_one_inner t (fun h => hqs (congrArg _ h))
  · rw [hperm1]; exact not_collinear_two_inner_one_outer t (fun h => hps (congrArg _ h))
  · exact not_collinear_two_inner_one_outer t (fun h => hpq (congrArg _ h))
  · exact not_collinear_three_inner t (fun h => hpq (congrArg _ h))
      (fun h => hps (congrArg _ h)) (fun h => hqs (congrArg _ h))

end Erdos1082
