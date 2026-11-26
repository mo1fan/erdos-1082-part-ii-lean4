import Erdos1082.NumberTheory
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Polynomial IntermediateField

namespace Erdos1082

/-- The half-step angle `α t = π / 2^(t + 2)` for the `t`-th configuration (`k = 2^(t+2)`). -/
noncomputable def α (t : ℕ) : ℝ := Real.pi / (2 ^ (t + 2) : ℝ)

/-- `y₀ t = 2 cos(α t)`, generator of the field `K = ℚ(y₀)` of degree `2^(t+1)`. -/
noncomputable def y₀ (t : ℕ) : ℝ := 2 * Real.cos (α t)

/-- `x₀ t = 2 cos(2 α t)`, generator of the subfield `L = ℚ(x₀)` of degree `2^t`. -/
noncomputable def x₀ (t : ℕ) : ℝ := 2 * Real.cos (2 * α t)

/-- Inner ring radius `r t = √(1 + sin²(α t)) - sin(α t) ∈ (0, 1)`. -/
noncomputable def r (t : ℕ) : ℝ := Real.sqrt (1 + Real.sin (α t) ^ 2) - Real.sin (α t)

lemma PQ_succ (s : ℕ) : PQ (s + 1) = (PQ s).comp (X ^ 2 - C 2) := by
  dsimp only [PQ]
  rw [P, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C]
  simp

lemma aeval_PQ_cos (s : ℕ) :
    Polynomial.aeval (2 * Real.cos (Real.pi / (2 ^ (s + 1) : ℝ))) (PQ s) = 0 := by
  induction s with
  | zero =>
    have h0 : PQ 0 = X := by simp [PQ, P]
    rw [h0, aeval_X]
    have hp : Real.pi / (2 ^ (0 + 1) : ℝ) = Real.pi / 2 := by norm_num
    rw [hp, Real.cos_pi_div_two]
    ring
  | succ k ih =>
    rw [PQ_succ, Polynomial.aeval_comp]
    have hstep :
        Polynomial.aeval (2 * Real.cos (Real.pi / (2 ^ (k + 1 + 1) : ℝ))) (X ^ 2 - C (2 : ℚ)) =
          2 * Real.cos (Real.pi / (2 ^ (k + 1) : ℝ)) := by
      simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_ofNat]
      have harg : 2 * (Real.pi / (2 ^ (k + 1 + 1) : ℝ)) = Real.pi / (2 ^ (k + 1) : ℝ) := by
        rw [pow_succ]
        field_simp
      have h2 := Real.cos_two_mul (Real.pi / (2 ^ (k + 1 + 1) : ℝ))
      rw [harg] at h2
      linarith
    rw [hstep]
    exact ih

lemma aeval_PQ_y₀ (t : ℕ) : Polynomial.aeval (y₀ t) (PQ (t + 1)) = 0 := by
  simpa [y₀, α] using aeval_PQ_cos (t + 1)

lemma aeval_PQ_x₀ (t : ℕ) : Polynomial.aeval (x₀ t) (PQ t) = 0 := by
  have harg : 2 * α t = Real.pi / (2 ^ (t + 1) : ℝ) := by
    unfold α
    rw [pow_succ]
    field_simp
  simpa [x₀, harg] using aeval_PQ_cos t

lemma y₀_sq_sub_two (t : ℕ) : y₀ t ^ 2 - 2 = x₀ t := by
  unfold y₀ x₀
  have h := Real.cos_two_mul (α t)
  linarith

lemma four_mul_one_add_sin_sq (t : ℕ) :
    4 * (1 + Real.sin (α t) ^ 2) = 6 - x₀ t := by
  unfold x₀
  have h1 := Real.cos_two_mul (α t)
  have h2 := Real.sin_sq_add_cos_sq (α t)
  linarith

lemma r_add_sin_sq (t : ℕ) : (2 * (r t + Real.sin (α t))) ^ 2 = 6 - x₀ t := by
  have hpos : 0 ≤ 1 + Real.sin (α t) ^ 2 := by positivity
  have hr : r t + Real.sin (α t) = Real.sqrt (1 + Real.sin (α t) ^ 2) := by
    unfold r; ring
  rw [hr, mul_pow, Real.sq_sqrt hpos]
  linarith [four_mul_one_add_sin_sq t]

lemma r_sq_add_two_r_sin (t : ℕ) : r t ^ 2 + 2 * r t * Real.sin (α t) = 1 := by
  have h := r_add_sin_sq t
  have h2 := four_mul_one_add_sin_sq t
  nlinarith

lemma isIntegral_y₀ (t : ℕ) : IsIntegral ℚ (y₀ t) :=
  ⟨PQ (t + 1), PQ_monic (t + 1), aeval_PQ_y₀ t⟩

lemma isIntegral_x₀ (t : ℕ) : IsIntegral ℚ (x₀ t) :=
  ⟨PQ t, PQ_monic t, aeval_PQ_x₀ t⟩

lemma minpoly_y₀ (t : ℕ) : minpoly ℚ (y₀ t) = PQ (t + 1) :=
  (minpoly.eq_of_irreducible_of_monic (PQ_irreducible (t + 1)) (aeval_PQ_y₀ t) (PQ_monic (t + 1))).symm

lemma minpoly_x₀ (t : ℕ) : minpoly ℚ (x₀ t) = PQ t :=
  (minpoly.eq_of_irreducible_of_monic (PQ_irreducible t) (aeval_PQ_x₀ t) (PQ_monic t)).symm

/-- Every `cos(m · α t)` for `m : ℤ` lies in `ℚ⟮y₀ t⟯`. -/
lemma two_cos_nat_mul_mem (t : ℕ) : ∀ n : ℕ, 2 * Real.cos ((n : ℝ) * α t) ∈ ℚ⟮y₀ t⟯ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
      exact IntermediateField.algebraMap_mem ℚ⟮y₀ t⟯ 2
    | 1 =>
      simp only [Nat.cast_one, one_mul]
      exact mem_adjoin_simple_self ℚ (y₀ t)
    | m + 2 =>
      have hrec : 2 * Real.cos (((m + 2 : ℕ) : ℝ) * α t) =
          y₀ t * (2 * Real.cos (((m + 1 : ℕ) : ℝ) * α t)) -
            2 * Real.cos ((m : ℝ) * α t) := by
        unfold y₀
        have ha : ((m + 2 : ℕ) : ℝ) * α t = ((m + 1 : ℕ) : ℝ) * α t + α t := by push_cast; ring
        have hb : (m : ℝ) * α t = ((m + 1 : ℕ) : ℝ) * α t - α t := by push_cast; ring
        rw [ha, hb, Real.cos_add, Real.cos_sub]
        ring
      rw [hrec]
      exact sub_mem (mul_mem (mem_adjoin_simple_self ℚ (y₀ t)) (ih (m + 1) (by omega)))
        (ih m (by omega))

lemma cos_int_mul_mem (t : ℕ) (m : ℤ) : Real.cos ((m : ℝ) * α t) ∈ ℚ⟮y₀ t⟯ := by
  have hnat : ∀ n : ℕ, Real.cos ((n : ℝ) * α t) ∈ ℚ⟮y₀ t⟯ := by
    intro n
    have h2 := two_cos_nat_mul_mem t n
    have hdiv : Real.cos ((n : ℝ) * α t) = (2 * Real.cos ((n : ℝ) * α t)) / 2 := by ring
    rw [hdiv]
    exact div_mem h2 (IntermediateField.algebraMap_mem ℚ⟮y₀ t⟯ 2)
  cases m with
  | ofNat n =>
    simpa using hnat n
  | negSucc n =>
    have heq : ((Int.negSucc n : ℤ) : ℝ) * α t = -(((n + 1 : ℕ) : ℝ) * α t) := by
      push_cast; ring
    rw [heq, Real.cos_neg]
    exact hnat (n + 1)

lemma sin_α_mem (t : ℕ) : Real.sin (α t) ∈ ℚ⟮y₀ t⟯ := by
  have harg : (((2 ^ (t + 1) - 1 : ℕ) : ℤ) : ℝ) * α t = Real.pi / 2 - α t := by
    have h1 : (1 : ℕ) ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
    rw [Int.cast_natCast, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    unfold α
    rw [pow_succ]
    field_simp
    ring
  have hsin : Real.sin (α t) = Real.cos ((((2 ^ (t + 1) - 1 : ℕ) : ℤ) : ℝ) * α t) := by
    rw [harg, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [hsin]
  exact cos_int_mul_mem t _

lemma y₀_not_mem_adjoin_x₀ (t : ℕ) : y₀ t ∉ ℚ⟮x₀ t⟯ := by
  intro hmem
  haveI : Module.Finite ℚ ℚ⟮x₀ t⟯ := (IntermediateField.adjoin.powerBasis (isIntegral_x₀ t)).finite
  have hle : ℚ⟮y₀ t⟯ ≤ ℚ⟮x₀ t⟯ := IntermediateField.adjoin_simple_le_iff.mpr hmem
  have hinj : Function.Injective (IntermediateField.inclusion hle).toLinearMap :=
    (IntermediateField.inclusion hle).injective
  have hfin : Module.finrank ℚ ℚ⟮y₀ t⟯ ≤ Module.finrank ℚ ℚ⟮x₀ t⟯ :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [IntermediateField.adjoin.finrank (isIntegral_y₀ t), minpoly_y₀, PQ_natDegree,
      IntermediateField.adjoin.finrank (isIntegral_x₀ t), minpoly_x₀, PQ_natDegree] at hfin
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  rw [pow_succ] at hfin
  omega

/-- Every element of `ℚ⟮y₀ t⟯` has the form `a + b * y₀ t` with `a, b ∈ ℚ⟮x₀ t⟯`. -/
lemma mem_adjoin_y₀_decomp (t : ℕ) {z : ℝ} (hz : z ∈ ℚ⟮y₀ t⟯) :
    ∃ a ∈ ℚ⟮x₀ t⟯, ∃ b ∈ ℚ⟮x₀ t⟯, z = a + b * y₀ t := by
  let L := ℚ⟮x₀ t⟯
  have hxL : x₀ t ∈ L := mem_adjoin_simple_self ℚ (x₀ t)
  have hy2 : y₀ t ^ 2 = x₀ t + 2 := by linarith [y₀_sq_sub_two t]
  have hy2L : x₀ t + 2 ∈ L := add_mem hxL (IntermediateField.algebraMap_mem L 2)
  have hdenom_ne : ∀ a ∈ L, ∀ b ∈ L, a + b * y₀ t ≠ 0 → a ^ 2 - b ^ 2 * (x₀ t + 2) ≠ 0 := by
    intro a ha b hb hne h0
    have hsq : a ^ 2 = (b * y₀ t) ^ 2 := by
      rw [mul_pow, hy2]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · by_cases hb0 : b = 0
      · subst hb0; simp at hpos; exact hne (by simp [hpos])
      · have hy : y₀ t = a / b := by field_simp [hb0]; linarith
        exact y₀_not_mem_adjoin_x₀ t (hy ▸ div_mem ha hb)
    · by_cases hb0 : b = 0
      · subst hb0; simp at hneg; exact hne (by simp [hneg])
      · have hy : y₀ t = -a / b := by field_simp [hb0]; linarith
        exact y₀_not_mem_adjoin_x₀ t (hy ▸ div_mem (neg_mem ha) hb)
  let M : IntermediateField ℚ ℝ :=
    { carrier := {w : ℝ | ∃ a ∈ L, ∃ b ∈ L, w = a + b * y₀ t}
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, add_mem ha₁ ha₂, b₁ + b₂, add_mem hb₁ hb₂, by ring⟩
      zero_mem' := ⟨0, zero_mem L, 0, zero_mem L, by ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂ + b₁ * b₂ * (x₀ t + 2),
          add_mem (mul_mem ha₁ ha₂) (mul_mem (mul_mem hb₁ hb₂) hy2L),
          a₁ * b₂ + b₁ * a₂,
          add_mem (mul_mem ha₁ hb₂) (mul_mem hb₁ ha₂), ?_⟩
        linear_combination b₁ * b₂ * hy2
      one_mem' := ⟨1, one_mem L, 0, zero_mem L, by ring⟩
      inv_mem' := by
        rintro w ⟨a, ha, b, hb, rfl⟩
        by_cases hw : a + b * y₀ t = 0
        · rw [hw, inv_zero]
          exact ⟨0, zero_mem L, 0, zero_mem L, by ring⟩
        · have hd : a ^ 2 - b ^ 2 * (x₀ t + 2) ≠ 0 := hdenom_ne a ha b hb hw
          have hdL : a ^ 2 - b ^ 2 * (x₀ t + 2) ∈ L :=
            sub_mem (pow_mem ha 2) (mul_mem (pow_mem hb 2) hy2L)
          refine ⟨a / (a ^ 2 - b ^ 2 * (x₀ t + 2)), div_mem ha hdL,
            -b / (a ^ 2 - b ^ 2 * (x₀ t + 2)), div_mem (neg_mem hb) hdL, ?_⟩
          apply inv_eq_of_mul_eq_one_right
          field_simp [hd]
          linear_combination -b ^ 2 * hy2
      algebraMap_mem' := fun q => ⟨algebraMap ℚ ℝ q, IntermediateField.algebraMap_mem L q, 0, zero_mem L, by ring⟩ }
  have hyM : y₀ t ∈ M := ⟨0, zero_mem L, 1, one_mem L, by ring⟩
  have hle : ℚ⟮y₀ t⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.mpr hyM
  exact hle hz

/-- Norm of `xL + c` in `L = ℚ⟮x₀ t⟯` equals `(-1)^(2^t) * (PQ t).eval (-c)`. -/
lemma norm_xL_add_rat (t : ℕ) (c : ℚ) :
    Algebra.norm ℚ
      (IntermediateField.AdjoinSimple.gen ℚ (x₀ t) + algebraMap ℚ ℚ⟮x₀ t⟯ c) =
      (-1) ^ (2 ^ t) * (PQ t).eval (-c) := by
  let g : ℝ := x₀ t + (c : ℝ)
  let q : ℚ[X] := (PQ t).comp (X - C c)
  have hq_monic : q.Monic :=
    (PQ_monic t).comp (monic_X_sub_C c) (by rw [natDegree_X_sub_C]; norm_num)
  have hq_aeval : Polynomial.aeval g q = 0 := by
    unfold q g
    rw [Polynomial.aeval_comp]
    have hsub : Polynomial.aeval (x₀ t + (c : ℝ)) (X - C c) = x₀ t := by
      simp only [map_sub, aeval_X, aeval_C, eq_ratCast]
      ring
    rw [hsub]
    exact aeval_PQ_x₀ t
  have hq_irred : Irreducible q := by
    have heq : q = Polynomial.algEquivAevalXAddC (-c) (PQ t) := by
      unfold q
      change (PQ t).comp (X - C c) = Polynomial.aeval (X + C (-c)) (PQ t)
      rw [Polynomial.aeval_def, Polynomial.comp, Polynomial.algebraMap_eq]
      simp [sub_eq_add_neg]
    rw [heq]
    exact (MulEquiv.irreducible_iff
      (Polynomial.algEquivAevalXAddC (-c)).toRingEquiv.toMulEquiv).mpr (PQ_irreducible t)
  have hg_int : IsIntegral ℚ g := ⟨q, hq_monic, hq_aeval⟩
  have hmin_g : minpoly ℚ g = q :=
    (minpoly.eq_of_irreducible_of_monic hq_irred hq_aeval hq_monic).symm
  have hEq : ℚ⟮g⟯ = ℚ⟮x₀ t⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact add_mem (mem_adjoin_simple_self ℚ (x₀ t)) (IntermediateField.algebraMap_mem ℚ⟮x₀ t⟯ c)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hx : x₀ t = g - (c : ℝ) := by unfold g; ring
      rw [hx]
      exact sub_mem (mem_adjoin_simple_self ℚ g) (IntermediateField.algebraMap_mem ℚ⟮g⟯ c)
  let e : ℚ⟮g⟯ ≃ₐ[ℚ] ℚ⟮x₀ t⟯ := IntermediateField.equivOfEq hEq
  let pb : PowerBasis ℚ ℚ⟮x₀ t⟯ := (IntermediateField.adjoin.powerBasis hg_int).map e
  have hgen : pb.gen = IntermediateField.AdjoinSimple.gen ℚ (x₀ t) + algebraMap ℚ ℚ⟮x₀ t⟯ c := by
    apply Subtype.ext
    change g = x₀ t + (c : ℝ)
    rfl
  have hdim : pb.dim = 2 ^ t := by
    change (IntermediateField.adjoin.powerBasis hg_int).dim = 2 ^ t
    rw [IntermediateField.adjoin.powerBasis_dim hg_int, hmin_g]
    unfold q
    rw [Polynomial.natDegree_comp, PQ_natDegree, natDegree_X_sub_C, mul_one]
  have hmin_gen : minpoly ℚ pb.gen = q := by
    apply (minpoly.eq_of_irreducible_of_monic hq_irred _ hq_monic).symm
    apply Subtype.ext
    have hval : (pb.gen : ℝ) = g := by
      rw [hgen]; rfl
    have haev : ((Polynomial.aeval pb.gen q : ℚ⟮x₀ t⟯) : ℝ) = Polynomial.aeval (pb.gen : ℝ) q := by
      simpa using (Polynomial.aeval_algHom_apply (IntermediateField.val ℚ⟮x₀ t⟯) pb.gen q).symm
    rw [haev, hval]
    exact hq_aeval
  have hnorm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [hmin_gen, hgen, hdim, coeff_zero_eq_eval_zero] at hnorm
  rw [hnorm]
  congr 1
  unfold q
  simp [eval_comp]

lemma norm_xL_add_two (t : ℕ) :
    Algebra.norm ℚ
      (IntermediateField.AdjoinSimple.gen ℚ (x₀ t) + algebraMap ℚ ℚ⟮x₀ t⟯ 2) = 2 := by
  rw [norm_xL_add_rat t 2]
  have heval : (PQ t).eval (-2) = (((P t).eval (-2) : ℤ) : ℚ) := by
    unfold PQ
    simpa using (Polynomial.eval_map_apply (f := Int.castRingHom ℚ) (p := P t) (x := (-2 : ℤ)))
  cases t with
  | zero =>
    simp [PQ, P]
  | succ k =>
    have heven : Even (2 ^ (k + 1)) := even_two.pow_of_ne_zero (by omega)
    rw [heven.neg_one_pow, one_mul, heval, P_eval_neg_two (k + 1) (by omega)]
    norm_num

lemma norm_six_sub_xL (t : ℕ) :
    Algebra.norm ℚ
      (algebraMap ℚ ℚ⟮x₀ t⟯ 6 - IntermediateField.AdjoinSimple.gen ℚ (x₀ t)) = (u t : ℚ) := by
  let xL := IntermediateField.AdjoinSimple.gen ℚ (x₀ t)
  have hneg : algebraMap ℚ ℚ⟮x₀ t⟯ 6 - xL = -(xL + algebraMap ℚ ℚ⟮x₀ t⟯ (-6)) := by
    rw [map_neg]; ring
  rw [hneg]
  let pb := IntermediateField.adjoin.powerBasis (isIntegral_x₀ t)
  have hdim : pb.dim = 2 ^ t := by
    rw [IntermediateField.adjoin.powerBasis_dim (isIntegral_x₀ t), minpoly_x₀, PQ_natDegree]
  have hnorm_neg : ∀ z : ℚ⟮x₀ t⟯, Algebra.norm ℚ (-z) = (-1) ^ (2 ^ t) * Algebra.norm ℚ z := by
    intro z
    rw [Algebra.norm_eq_matrix_det pb.basis, map_neg, Matrix.det_neg, Fintype.card_fin,
        ← Algebra.norm_eq_matrix_det pb.basis, hdim]
  rw [hnorm_neg, norm_xL_add_rat t (-6), neg_neg]
  have hsign : (-1 : ℚ) ^ (2 ^ t) * ((-1 : ℚ) ^ (2 ^ t) * (PQ t).eval 6) = (PQ t).eval 6 := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [hsign]
  unfold PQ u
  simpa using (Polynomial.eval_map_apply (f := Int.castRingHom ℚ) (p := P t) (x := (6 : ℤ)))

/-- Key Algebraic Obstruction: `r t ∉ ℚ(2 cos(α t))` for every `t : ℕ`. -/
theorem r_not_mem_adjoin (t : ℕ) : r t ∉ ℚ⟮y₀ t⟯ := by
  intro hr_mem
  have hz_mem : 2 * (r t + Real.sin (α t)) ∈ ℚ⟮y₀ t⟯ :=
    mul_mem (IntermediateField.algebraMap_mem ℚ⟮y₀ t⟯ 2) (add_mem hr_mem (sin_α_mem t))
  rcases mem_adjoin_y₀_decomp t hz_mem with ⟨a, haL, b, hbL, hab⟩
  have hsq : (a + b * y₀ t) ^ 2 = 6 - x₀ t := by
    rw [← hab, r_add_sin_sq t]
  have hy2 : y₀ t ^ 2 = x₀ t + 2 := by linarith [y₀_sq_sub_two t]
  have hab0 : a = 0 ∨ b = 0 := by
    by_contra h
    push Not at h
    have h2ab : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h.1) h.2
    have hy_eq : y₀ t = ((6 - x₀ t) - (a ^ 2 + b ^ 2 * (x₀ t + 2))) / (2 * a * b) := by
      rw [eq_div_iff h2ab]
      linear_combination hsq - b ^ 2 * hy2
    have hxL : x₀ t ∈ ℚ⟮x₀ t⟯ := mem_adjoin_simple_self ℚ (x₀ t)
    have hmem : y₀ t ∈ ℚ⟮x₀ t⟯ := by
      rw [hy_eq]
      exact div_mem
        (sub_mem (sub_mem (IntermediateField.algebraMap_mem ℚ⟮x₀ t⟯ 6) hxL)
          (add_mem (pow_mem haL 2)
            (mul_mem (pow_mem hbL 2) (add_mem hxL (IntermediateField.algebraMap_mem ℚ⟮x₀ t⟯ 2)))))
        (mul_mem (mul_mem (IntermediateField.algebraMap_mem ℚ⟮x₀ t⟯ 2) haL) hbL)
    exact y₀_not_mem_adjoin_x₀ t hmem
  let xL : ℚ⟮x₀ t⟯ := IntermediateField.AdjoinSimple.gen ℚ (x₀ t)
  rcases hab0 with rfl | rfl
  · -- Case `a = 0`: `(b * (xL + 2))² = (6 - xL) * (xL + 2)` in `L`.
    let bL : ℚ⟮x₀ t⟯ := ⟨b, hbL⟩
    have hL : (bL * (xL + algebraMap ℚ ℚ⟮x₀ t⟯ 2)) ^ 2 =
        (algebraMap ℚ ℚ⟮x₀ t⟯ 6 - xL) * (xL + algebraMap ℚ ℚ⟮x₀ t⟯ 2) := by
      apply Subtype.ext
      change (b * (x₀ t + 2)) ^ 2 = (6 - x₀ t) * (x₀ t + 2)
      linear_combination (x₀ t + 2) * hsq - b ^ 2 * (x₀ t + 2) * hy2
    have hnorm := congrArg (Algebra.norm ℚ) hL
    simp only [map_pow, map_mul, xL] at hnorm
    rw [norm_six_sub_xL t, norm_xL_add_two t] at hnorm
    have hnorm' : (Algebra.norm ℚ bL * 2) ^ 2 = (2 * u t : ℚ) := by
      push_cast; linarith
    exact two_u_not_rat_square t _ hnorm'
  · -- Case `b = 0`: `aL² = 6 - xL` in `L`.
    let aL : ℚ⟮x₀ t⟯ := ⟨a, haL⟩
    have hL : aL ^ 2 = algebraMap ℚ ℚ⟮x₀ t⟯ 6 - xL := by
      apply Subtype.ext
      change a ^ 2 = 6 - x₀ t
      linear_combination hsq
    have hnorm := congrArg (Algebra.norm ℚ) hL
    simp only [map_pow, xL] at hnorm
    rw [norm_six_sub_xL t] at hnorm
    exact u_not_rat_square t _ hnorm

end Erdos1082
