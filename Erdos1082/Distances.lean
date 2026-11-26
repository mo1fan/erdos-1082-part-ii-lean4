import Erdos1082.Config

namespace Erdos1082

/-- Number of distinct distances from a point `x` to all other points in `S`. -/
noncomputable def distinctDistancesFrom (S : Finset R2) (x : R2) : ℕ :=
  ((S.erase x).image (fun y => dist x y)).card

/-- Polar Euclidean distance formula in `R2`. -/
lemma dist_pt_polar (R₁ R₂ θ₁ θ₂ : ℝ) :
    dist (pt (R₁ * Real.cos θ₁) (R₁ * Real.sin θ₁))
         (pt (R₂ * Real.cos θ₂) (R₂ * Real.sin θ₂)) =
      Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos (θ₁ - θ₂)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [pt_apply_zero, pt_apply_one, Real.dist_eq, sq_abs]
  congr 1
  have h1 := Real.cos_sq_add_sin_sq θ₁
  have h2 := Real.cos_sq_add_sin_sq θ₂
  rw [Real.cos_sub]
  linear_combination R₁ ^ 2 * h1 + R₂ ^ 2 * h2

/-- Periodic invariance: shifting by a multiple of `2 * k t` preserves `cos(· * α t)`. -/
lemma cos_add_two_k_mul_α (t : ℕ) (m : ℤ) (θ : ℝ) :
    Real.cos (θ + (m : ℝ) * (2 * (k t : ℝ) * α t)) = Real.cos θ := by
  have h2pi : 2 * (k t : ℝ) * α t = 2 * Real.pi := by
    unfold α k; push_cast; field_simp
  rw [h2pi]
  simpa [mul_comm, mul_assoc] using Real.cos_add_int_mul_two_pi θ m

lemma cos_two_k_sub_α (t : ℕ) (θ : ℝ) :
    Real.cos (2 * (k t : ℝ) * α t - θ) = Real.cos θ := by
  have h2pi : 2 * (k t : ℝ) * α t = 2 * Real.pi := by
    unfold α k; push_cast; field_simp
  rw [h2pi]
  have h := Real.cos_add_int_mul_two_pi (-θ) 1
  rw [Real.cos_neg] at h
  simp [sub_eq_add_neg, add_comm]

/-- The three parameterized distance functions for `A t`. -/
noncomputable def outerDist (t d : ℕ) : ℝ :=
  Real.sqrt (2 - 2 * Real.cos (2 * (d : ℝ) * α t))

noncomputable def innerDist (t d : ℕ) : ℝ :=
  Real.sqrt (2 * r t ^ 2 - 2 * r t ^ 2 * Real.cos (2 * (d : ℝ) * α t))

noncomputable def crossDist (t c : ℕ) : ℝ :=
  Real.sqrt (1 + r t ^ 2 - 2 * r t * Real.cos ((2 * (c : ℝ) + 1) * α t))

/-- Outer-ring collision: `outerDist t (2^t) = crossDist t (2^t)`. -/
lemma outerDist_eq_crossDist (t : ℕ) : outerDist t (2 ^ t) = crossDist t (2 ^ t) := by
  unfold outerDist crossDist
  apply congrArg Real.sqrt
  have hq : 2 * ((2 ^ t : ℕ) : ℝ) * α t = Real.pi / 2 := by
    unfold α
    have hpow : (2 : ℝ) ^ (t + 2) = 4 * (2 : ℝ) ^ t := by
      rw [pow_add]; norm_num; ring
    push_cast
    rw [hpow]; field_simp; ring
  have hc1 : Real.cos (2 * ((2 ^ t : ℕ) : ℝ) * α t) = 0 := by
    rw [hq, Real.cos_pi_div_two]
  have hc2 : Real.cos ((2 * ((2 ^ t : ℕ) : ℝ) + 1) * α t) = -Real.sin (α t) := by
    have harg : (2 * ((2 ^ t : ℕ) : ℝ) + 1) * α t = Real.pi / 2 + α t := by
      linarith [hq]
    rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  rw [hc1, hc2]
  have hr := r_sq_add_two_r_sin t
  linear_combination -hr

/-- Inner-ring collision: `innerDist t (2^t) = crossDist t (2^t - 1)`. -/
lemma innerDist_eq_crossDist (t : ℕ) : innerDist t (2 ^ t) = crossDist t (2 ^ t - 1) := by
  unfold innerDist crossDist
  apply congrArg Real.sqrt
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hq : 2 * ((2 ^ t : ℕ) : ℝ) * α t = Real.pi / 2 := by
    unfold α
    have hpow : (2 : ℝ) ^ (t + 2) = 4 * (2 : ℝ) ^ t := by
      rw [pow_add]; norm_num; ring
    push_cast
    rw [hpow]; field_simp; ring
  have hc1 : Real.cos (2 * ((2 ^ t : ℕ) : ℝ) * α t) = 0 := by
    rw [hq, Real.cos_pi_div_two]
  have hc2 : Real.cos ((2 * ((2 ^ t - 1 : ℕ) : ℝ) + 1) * α t) = Real.sin (α t) := by
    rw [Nat.cast_sub h1, Nat.cast_one]
    have harg : (2 * (((2 ^ t : ℕ) : ℝ) - 1) + 1) * α t = Real.pi / 2 - α t := by
      linarith [hq]
    rw [harg, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  rw [hc1, hc2]
  have hr := r_sq_add_two_r_sin t
  linear_combination hr

private lemma cos_fold_even (t : ℕ) {i j : Fin (k t)} (hij : i ≠ j) :
    ∃ d : ℕ, d ∈ Finset.Icc 1 (2 ^ (t + 1)) ∧
      Real.cos (2 * ((i : ℝ) - (j : ℝ)) * α t) = Real.cos (2 * (d : ℝ) * α t) := by
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  have hu : ∃ u : ℕ, 1 ≤ u ∧ u < k t ∧
      Real.cos (2 * ((i : ℝ) - (j : ℝ)) * α t) = Real.cos (2 * (u : ℝ) * α t) := by
    by_cases hle : (j : ℕ) ≤ (i : ℕ)
    · refine ⟨(i : ℕ) - (j : ℕ), by omega, by have := i.isLt; omega, ?_⟩
      rw [Nat.cast_sub hle]
    · refine ⟨(j : ℕ) - (i : ℕ), by omega, by have := j.isLt; omega, ?_⟩
      rw [Nat.cast_sub (by omega)]
      have harg : 2 * ((i : ℝ) - (j : ℝ)) * α t = -(2 * ((j : ℝ) - (i : ℝ)) * α t) := by ring
      rw [harg, Real.cos_neg]
  rcases hu with ⟨u, hu1, huk, hcos⟩
  have hk_eq : k t = 2 * 2 ^ (t + 1) := by unfold k; rw [pow_succ]; ring
  by_cases hmid : u ≤ 2 ^ (t + 1)
  · exact ⟨u, Finset.mem_Icc.mpr ⟨hu1, hmid⟩, hcos⟩
  · refine ⟨k t - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hcos, Nat.cast_sub huk.le]
    have harg : 2 * ((k t : ℝ) - (u : ℝ)) * α t = 2 * (k t : ℝ) * α t - 2 * (u : ℝ) * α t := by ring
    rw [harg, cos_two_k_sub_α]

private lemma cos_fold_odd (t : ℕ) (i j : Fin (k t)) :
    ∃ c : ℕ, c ∈ Finset.range (2 ^ (t + 1)) ∧
      Real.cos ((2 * ((i : ℝ) - (j : ℝ)) + 1) * α t) = Real.cos ((2 * (c : ℝ) + 1) * α t) := by
  have hu : ∃ u : ℕ, u < k t ∧
      Real.cos ((2 * ((i : ℝ) - (j : ℝ)) + 1) * α t) = Real.cos ((2 * (u : ℝ) + 1) * α t) := by
    by_cases hle : (j : ℕ) ≤ (i : ℕ)
    · refine ⟨(i : ℕ) - (j : ℕ), by have := i.isLt; omega, ?_⟩
      rw [Nat.cast_sub hle]
    · refine ⟨k t + (i : ℕ) - (j : ℕ), by have := i.isLt; have := j.isLt; omega, ?_⟩
      have hjle : (j : ℕ) ≤ k t + (i : ℕ) := by have := j.isLt; omega
      rw [Nat.cast_sub hjle, Nat.cast_add]
      have harg : (2 * ((k t : ℝ) + (i : ℝ) - (j : ℝ)) + 1) * α t =
          (2 * ((i : ℝ) - (j : ℝ)) + 1) * α t + (1 : ℤ) * (2 * (k t : ℝ) * α t) := by
        push_cast; ring
      rw [harg, cos_add_two_k_mul_α]
  rcases hu with ⟨u, huk, hcos⟩
  have hk_eq : k t = 2 * 2 ^ (t + 1) := by unfold k; rw [pow_succ]; ring
  by_cases hmid : u < 2 ^ (t + 1)
  · exact ⟨u, Finset.mem_range.mpr hmid, hcos⟩
  · refine ⟨k t - 1 - u, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hcos, Nat.cast_sub (by omega), Nat.cast_sub (by have := k_pos t; omega), Nat.cast_one]
    have harg : (2 * ((k t : ℝ) - 1 - (u : ℝ)) + 1) * α t =
        2 * (k t : ℝ) * α t - (2 * (u : ℝ) + 1) * α t := by ring
    rw [harg, cos_two_k_sub_α]

private lemma card_cover_le (t : ℕ) (f g : ℕ → ℝ) :
    (((Finset.Icc 1 (2 ^ (t + 1))).erase (2 ^ t)).image f ∪
      (Finset.range (2 ^ (t + 1))).image g).card ≤ (A t).card / 2 - 1 := by
  have hq_mem : 2 ^ t ∈ Finset.Icc 1 (2 ^ (t + 1)) := by
    rw [Finset.mem_Icc]
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨h1, h2⟩
  have h1 : (((Finset.Icc 1 (2 ^ (t + 1))).erase (2 ^ t)).image f).card ≤ 2 ^ (t + 1) - 1 := by
    calc (((Finset.Icc 1 (2 ^ (t + 1))).erase (2 ^ t)).image f).card
        ≤ ((Finset.Icc 1 (2 ^ (t + 1))).erase (2 ^ t)).card := Finset.card_image_le
      _ = (Finset.Icc 1 (2 ^ (t + 1))).card - 1 := Finset.card_erase_of_mem hq_mem
      _ = 2 ^ (t + 1) - 1 := by simp [Nat.card_Icc]
  have h2 : ((Finset.range (2 ^ (t + 1))).image g).card ≤ 2 ^ (t + 1) := by
    calc ((Finset.range (2 ^ (t + 1))).image g).card
        ≤ (Finset.range (2 ^ (t + 1))).card := Finset.card_image_le
      _ = 2 ^ (t + 1) := Finset.card_range _
  have hu := Finset.card_union_le
    (((Finset.Icc 1 (2 ^ (t + 1))).erase (2 ^ t)).image f)
    ((Finset.range (2 ^ (t + 1))).image g)
  rw [A_card t]
  have hpow : 2 ^ (t + 3) / 2 = 2 * 2 ^ (t + 1) := by
    have : 2 ^ (t + 3) = 2 * (2 * 2 ^ (t + 1)) := by rw [pow_succ, pow_succ]; ring
    omega
  have hpos : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
  omega

/-- Main Pinned-Distance Bound: every point in `A t` sees at most `|A t|/2 - 1` distinct distances. -/
theorem A_pinned_le (t : ℕ) :
    ∀ x ∈ A t, distinctDistancesFrom (A t) x ≤ (A t).card / 2 - 1 := by
  intro x hx
  unfold distinctDistancesFrom
  rw [A, Finset.mem_union] at hx
  rcases hx with ho | hi
  · rcases Finset.mem_image.mp ho with ⟨i, _, rfl⟩
    refine (Finset.card_le_card ?_).trans (card_cover_le t (outerDist t) (crossDist t))
    intro val hval
    rcases Finset.mem_image.mp hval with ⟨y, hy, rfl⟩
    have hy_ne : y ≠ outerPt t i := (Finset.mem_erase.mp hy).1
    have hyA : y ∈ A t := (Finset.mem_erase.mp hy).2
    rw [A, Finset.mem_union] at hyA
    rcases hyA with hyo | hyi
    · rcases Finset.mem_image.mp hyo with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hy_ne (congrArg (outerPt t) h.symm)
      rcases cos_fold_even t hij with ⟨d, hd, hcos⟩
      have hdist : dist (outerPt t i) (outerPt t j) = outerDist t d := by
        unfold outerPt outerDist
        have hp := dist_pt_polar 1 1 (2 * (i : ℝ) * α t) (2 * (j : ℝ) * α t)
        simp only [one_mul, one_pow] at hp
        rw [hp]; apply congrArg Real.sqrt
        have harg : 2 * (i : ℝ) * α t - 2 * (j : ℝ) * α t = 2 * ((i : ℝ) - (j : ℝ)) * α t := by ring
        rw [harg, hcos]; ring
      rw [hdist]
      by_cases hdq : d = 2 ^ t
      · subst hdq
        rw [outerDist_eq_crossDist t]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨2 ^ t, Finset.mem_range.mpr ?_, rfl⟩)
        rw [pow_succ]; have := Nat.two_pow_pos t; omega
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨hdq, hd⟩, rfl⟩)
    · rcases Finset.mem_image.mp hyi with ⟨j, _, rfl⟩
      rcases cos_fold_odd t j i with ⟨c, hc, hcos⟩
      have hdist : dist (outerPt t i) (innerPt t j) = crossDist t c := by
        unfold outerPt innerPt crossDist
        have hp := dist_pt_polar 1 (r t) (2 * (i : ℝ) * α t) ((2 * (j : ℝ) + 1) * α t)
        simp only [one_mul, one_pow] at hp
        rw [hp]; apply congrArg Real.sqrt
        have harg : 2 * (i : ℝ) * α t - (2 * (j : ℝ) + 1) * α t =
            -((2 * ((j : ℝ) - (i : ℝ)) + 1) * α t) := by ring
        rw [harg, Real.cos_neg, hcos]; ring
      rw [hdist]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
  · rcases Finset.mem_image.mp hi with ⟨i, _, rfl⟩
    refine (Finset.card_le_card ?_).trans (card_cover_le t (innerDist t) (crossDist t))
    intro val hval
    rcases Finset.mem_image.mp hval with ⟨y, hy, rfl⟩
    have hy_ne : y ≠ innerPt t i := (Finset.mem_erase.mp hy).1
    have hyA : y ∈ A t := (Finset.mem_erase.mp hy).2
    rw [A, Finset.mem_union] at hyA
    rcases hyA with hyo | hyi
    · rcases Finset.mem_image.mp hyo with ⟨j, _, rfl⟩
      rcases cos_fold_odd t i j with ⟨c, hc, hcos⟩
      have hdist : dist (innerPt t i) (outerPt t j) = crossDist t c := by
        unfold outerPt innerPt crossDist
        have hp := dist_pt_polar (r t) 1 ((2 * (i : ℝ) + 1) * α t) (2 * (j : ℝ) * α t)
        simp only [one_mul, one_pow] at hp
        rw [hp]; apply congrArg Real.sqrt
        have harg : (2 * (i : ℝ) + 1) * α t - 2 * (j : ℝ) * α t =
            (2 * ((i : ℝ) - (j : ℝ)) + 1) * α t := by ring
        rw [harg, hcos]; ring
      rw [hdist]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    · rcases Finset.mem_image.mp hyi with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hy_ne (congrArg (innerPt t) h.symm)
      rcases cos_fold_even t hij with ⟨d, hd, hcos⟩
      have hdist : dist (innerPt t i) (innerPt t j) = innerDist t d := by
        unfold innerPt innerDist
        have hp := dist_pt_polar (r t) (r t) ((2 * (i : ℝ) + 1) * α t) ((2 * (j : ℝ) + 1) * α t)
        rw [hp]; apply congrArg Real.sqrt
        have harg : (2 * (i : ℝ) + 1) * α t - (2 * (j : ℝ) + 1) * α t =
            2 * ((i : ℝ) - (j : ℝ)) * α t := by ring
        rw [harg, hcos]; ring
      rw [hdist]
      by_cases hdq : d = 2 ^ t
      · subst hdq
        rw [innerDist_eq_crossDist t]
        refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨2 ^ t - 1, Finset.mem_range.mpr ?_, rfl⟩)
        rw [pow_succ]; have := Nat.two_pow_pos t; omega
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨hdq, hd⟩, rfl⟩)

end Erdos1082
