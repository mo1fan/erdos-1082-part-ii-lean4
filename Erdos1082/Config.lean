import Erdos1082.FieldObstruction
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Erdos1082

/-- The real Euclidean plane `ℝ²`. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in `R2`. -/
noncomputable def pt (x y : ℝ) : R2 := WithLp.toLp 2 ![x, y]

@[simp] lemma pt_apply_zero (x y : ℝ) : (pt x y).ofLp 0 = x := rfl
@[simp] lemma pt_apply_one (x y : ℝ) : (pt x y).ofLp 1 = y := rfl

/-- Half the number of points: `k t = 2^(t + 2)`. -/
def k (t : ℕ) : ℕ := 2 ^ (t + 2)

lemma k_pos (t : ℕ) : 0 < k t := Nat.two_pow_pos (t + 2)

lemma α_pos (t : ℕ) : 0 < α t := by
  unfold α; positivity

lemma α_le_pi_div_four (t : ℕ) : α t ≤ Real.pi / 4 := by
  unfold α
  have h4 : (4 : ℝ) ≤ (2 ^ (t + 2) : ℝ) := by
    have : 4 ≤ 2 ^ (t + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h4

lemma sin_α_pos (t : ℕ) : 0 < Real.sin (α t) := by
  apply Real.sin_pos_of_pos_of_lt_pi (α_pos t)
  linarith [α_le_pi_div_four t, Real.pi_pos]

lemma r_pos (t : ℕ) : 0 < r t := by
  unfold r
  have h1 : Real.sin (α t) ^ 2 < 1 + Real.sin (α t) ^ 2 := by linarith
  have h2 : Real.sin (α t) < Real.sqrt (1 + Real.sin (α t) ^ 2) :=
    calc Real.sin (α t) = Real.sqrt (Real.sin (α t) ^ 2) := (Real.sqrt_sq (sin_α_pos t).le).symm
      _ < Real.sqrt (1 + Real.sin (α t) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) h1
  linarith

lemma r_lt_one (t : ℕ) : r t < 1 := by
  have h := r_sq_add_two_r_sin t
  have hrp := r_pos t
  have hsp := sin_α_pos t
  have hsq : r t ^ 2 < 1 := by nlinarith
  nlinarith

/-- Outer ring vertex `O_j = (cos(2 j α), sin(2 j α))`. -/
noncomputable def outerPt (t : ℕ) (j : Fin (k t)) : R2 :=
  pt (Real.cos (2 * (j : ℝ) * α t)) (Real.sin (2 * (j : ℝ) * α t))

/-- Inner ring vertex `I_j = (r cos((2j+1)α), r sin((2j+1)α))`. -/
noncomputable def innerPt (t : ℕ) (j : Fin (k t)) : R2 :=
  pt (r t * Real.cos ((2 * (j : ℝ) + 1) * α t)) (r t * Real.sin ((2 * (j : ℝ) + 1) * α t))

private lemma angle_eq_of_cos_sin_eq (t : ℕ) {i j : Fin (k t)}
    (hc : Real.cos (2 * (i : ℝ) * α t) = Real.cos (2 * (j : ℝ) * α t))
    (hs : Real.sin (2 * (i : ℝ) * α t) = Real.sin (2 * (j : ℝ) * α t)) : i = j := by
  set θ : ℝ := 2 * ((i : ℝ) - (j : ℝ)) * α t
  have hθ_eq : θ = 2 * (i : ℝ) * α t - 2 * (j : ℝ) * α t := by ring
  have hsin0 : Real.sin θ = 0 := by
    rw [hθ_eq, Real.sin_sub, hc, hs]; ring
  have hcos1 : Real.cos θ = 1 := by
    rw [hθ_eq, Real.cos_sub, hc, hs]
    have := Real.sin_sq_add_cos_sq (2 * (j : ℝ) * α t)
    nlinarith
  rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨m, hm⟩
  have hk_ne : (k t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k_pos t).ne'
  have hmk : (m : ℝ) * (k t : ℝ) = 2 * ((i : ℝ) - (j : ℝ)) := by
    have hα : θ = (2 * ((i : ℝ) - (j : ℝ)) / (k t : ℝ)) * Real.pi := by
      dsimp only [θ]; unfold α k; push_cast; ring
    have hpi : (m : ℝ) * Real.pi = (2 * ((i : ℝ) - (j : ℝ)) / (k t : ℝ)) * Real.pi := by
      linarith
    have hm' : (m : ℝ) = 2 * ((i : ℝ) - (j : ℝ)) / (k t : ℝ) :=
      mul_right_cancel₀ Real.pi_pos.ne' hpi
    field_simp [hk_ne] at hm'
    linarith
  have hmkZ : m * (k t : ℤ) = 2 * ((i : ℤ) - (j : ℤ)) := by exact_mod_cast hmk
  have hi : (i : ℤ) < k t := by exact_mod_cast i.isLt
  have hj : (j : ℤ) < k t := by exact_mod_cast j.isLt
  have hi0 : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg _
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
  have hkpos : (0 : ℤ) < (k t : ℤ) := by exact_mod_cast k_pos t
  have hm_le : m ≤ 1 := by nlinarith
  have hm_ge : -1 ≤ m := by nlinarith
  have hm_cases : m = 0 ∨ m = 1 ∨ m = -1 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · have : (i : ℤ) = (j : ℤ) := by omega
    exact Fin.ext (by exact_mod_cast this)
  · rw [Int.cast_one, one_mul] at hm
    rw [← hm, Real.cos_pi] at hcos1; norm_num at hcos1
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hm
    rw [← hm, Real.cos_neg, Real.cos_pi] at hcos1; norm_num at hcos1

lemma outerPt_injective (t : ℕ) : Function.Injective (outerPt t) := by
  intro i j h
  have h0 : (outerPt t i).ofLp 0 = (outerPt t j).ofLp 0 := congrArg (fun p => p.ofLp 0) h
  have h1 : (outerPt t i).ofLp 1 = (outerPt t j).ofLp 1 := congrArg (fun p => p.ofLp 1) h
  exact angle_eq_of_cos_sin_eq t h0 h1

lemma innerPt_injective (t : ℕ) : Function.Injective (innerPt t) := by
  intro i j h
  have h0 : r t * Real.cos ((2 * (i : ℝ) + 1) * α t) =
      r t * Real.cos ((2 * (j : ℝ) + 1) * α t) := congrArg (fun p => p.ofLp 0) h
  have h1 : r t * Real.sin ((2 * (i : ℝ) + 1) * α t) =
      r t * Real.sin ((2 * (j : ℝ) + 1) * α t) := congrArg (fun p => p.ofLp 1) h
  have hc1 := mul_left_cancel₀ (r_pos t).ne' h0
  have hs1 := mul_left_cancel₀ (r_pos t).ne' h1
  have hc : Real.cos (2 * (i : ℝ) * α t) = Real.cos (2 * (j : ℝ) * α t) := by
    have hi : 2 * (i : ℝ) * α t = (2 * (i : ℝ) + 1) * α t - α t := by ring
    have hj : 2 * (j : ℝ) * α t = (2 * (j : ℝ) + 1) * α t - α t := by ring
    rw [hi, hj, Real.cos_sub, Real.cos_sub, hc1, hs1]
  have hs : Real.sin (2 * (i : ℝ) * α t) = Real.sin (2 * (j : ℝ) * α t) := by
    have hi : 2 * (i : ℝ) * α t = (2 * (i : ℝ) + 1) * α t - α t := by ring
    have hj : 2 * (j : ℝ) * α t = (2 * (j : ℝ) + 1) * α t - α t := by ring
    rw [hi, hj, Real.sin_sub, Real.sin_sub, hc1, hs1]
  exact angle_eq_of_cos_sin_eq t hc hs

lemma pt_sq_norm_outer (t : ℕ) (j : Fin (k t)) :
    (outerPt t j).ofLp 0 ^ 2 + (outerPt t j).ofLp 1 ^ 2 = 1 := by
  simp only [outerPt, pt_apply_zero, pt_apply_one]
  exact Real.cos_sq_add_sin_sq _

lemma pt_sq_norm_inner (t : ℕ) (j : Fin (k t)) :
    (innerPt t j).ofLp 0 ^ 2 + (innerPt t j).ofLp 1 ^ 2 = r t ^ 2 := by
  simp only [innerPt, pt_apply_zero, pt_apply_one]
  have h := Real.cos_sq_add_sin_sq ((2 * (j : ℝ) + 1) * α t)
  nlinarith

lemma outerPt_ne_innerPt (t : ℕ) (i j : Fin (k t)) : outerPt t i ≠ innerPt t j := by
  intro h
  have h1 := pt_sq_norm_outer t i
  have h2 := pt_sq_norm_inner t j
  rw [h] at h1
  have hrp := r_pos t
  have hrl := r_lt_one t
  nlinarith

/-- The finite point set `A_t = {O_j, I_j : j ∈ Fin (2^(t+2))}` of size `2^(t+3)`. -/
noncomputable def A (t : ℕ) : Finset R2 :=
  (Finset.univ.image (outerPt t)) ∪ (Finset.univ.image (innerPt t))

lemma A_card (t : ℕ) : (A t).card = 2 ^ (t + 3) := by
  unfold A
  have hdisj : Disjoint (Finset.univ.image (outerPt t)) (Finset.univ.image (innerPt t)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, _, hj⟩
    exact outerPt_ne_innerPt t i j hj.symm
  rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (outerPt_injective t),
      Finset.card_image_of_injective _ (innerPt_injective t),
      Finset.card_univ, Fintype.card_fin]
  unfold k
  ring

end Erdos1082
