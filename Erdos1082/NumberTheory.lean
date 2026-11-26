import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Polynomial

namespace Erdos1082

/-- The iterated Chebyshev-type integer polynomials: `P 0 = X`, `P (s+1) = P_s(X² - 2)`. -/
noncomputable def P : ℕ → ℤ[X]
  | 0 => X
  | s + 1 => (P s).comp (X ^ 2 - C 2)

/-- The corresponding polynomials over `ℚ`. -/
noncomputable def PQ (s : ℕ) : ℚ[X] := (P s).map (Int.castRingHom ℚ)

lemma P_eval_succ (s : ℕ) (x : ℤ) : (P (s + 1)).eval x = ((P s).eval x) ^ 2 - 2 := by
  induction s generalizing x with
  | zero => simp [P]
  | succ k ih =>
    have h1 : (P (k + 2)).eval x = (P (k + 1)).eval (x ^ 2 - 2) := by
      simp [P, eval_comp]
    have h2 : (P (k + 1)).eval x = (P k).eval (x ^ 2 - 2) := by
      simp [P, eval_comp]
    rw [h1, h2]
    exact ih (x ^ 2 - 2)

private lemma x2_sub_2_monic : (X ^ 2 - C (2 : ℤ)).Monic := by
  monicity!

private lemma x2_sub_2_natDegree : (X ^ 2 - C (2 : ℤ)).natDegree = 2 := by
  compute_degree!

lemma P_monic (s : ℕ) : (P s).Monic := by
  induction s with
  | zero => exact monic_X
  | succ k ih =>
    exact ih.comp x2_sub_2_monic (by rw [x2_sub_2_natDegree]; norm_num)

lemma P_natDegree (s : ℕ) : (P s).natDegree = 2 ^ s := by
  induction s with
  | zero => simp [P]
  | succ k ih =>
    rw [P, natDegree_comp, ih, x2_sub_2_natDegree]
    ring

lemma PQ_monic (s : ℕ) : (PQ s).Monic := (P_monic s).map _

lemma PQ_natDegree (s : ℕ) : (PQ s).natDegree = 2 ^ s := by
  rw [PQ, (P_monic s).natDegree_map, P_natDegree]

lemma P_eval_neg_two (t : ℕ) (ht : 1 ≤ t) : (P t).eval (-2) = 2 := by
  cases t with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simp [P]
    | succ m ih =>
      rw [P_eval_succ, ih (by omega)]
      norm_num

lemma P_coeff_zero (s : ℕ) : (P (s + 1)).coeff 0 = if s = 0 then -2 else 2 := by
  have h0 : (P (s + 1)).coeff 0 = (P (s + 1)).eval 0 := by rw [coeff_zero_eq_eval_zero]
  rw [h0, P, eval_comp]
  simp only [eval_sub, eval_pow, eval_X, eval_C, zero_pow (by norm_num : 2 ≠ 0), zero_sub]
  cases s with
  | zero => simp [P]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact P_eval_neg_two (m + 1) (by omega)

/-- Mod 2, `P s` reduces to `X ^ (2 ^ s)` in `(ZMod 2)[X]`. -/
lemma P_map_zmod2 (s : ℕ) : (P s).map (Int.castRingHom (ZMod 2)) = X ^ (2 ^ s) := by
  induction s with
  | zero => simp [P]
  | succ k ih =>
    rw [P, Polynomial.map_comp, ih]
    have h2 : (X ^ 2 - C (2 : ℤ)).map (Int.castRingHom (ZMod 2)) = X ^ 2 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C]
      have hz : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
      rw [hz, map_zero, sub_zero]
    rw [h2, X_pow_comp, ← pow_mul]
    congr 1
    ring

/-- Every non-leading coefficient of `P s` is divisible by 2. -/
lemma two_dvd_P_coeff (s n : ℕ) (hn : n < 2 ^ s) : (2 : ℤ) ∣ (P s).coeff n := by
  change ((2 : ℕ) : ℤ) ∣ (P s).coeff n
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := congrArg (fun f => f.coeff n) (P_map_zmod2 s)
  simp only [coeff_map, coeff_X_pow, eq_intCast, Nat.ne_of_lt hn, ↓reduceIte] at h
  exact h

/-- `P s` is irreducible over `ℤ` for all `s ≥ 1` by Eisenstein's criterion at `p = 2`. -/
theorem P_irreducible (s : ℕ) (hs : 1 ≤ s) : Irreducible (P s) := by
  cases s with
  | zero => omega
  | succ k =>
    have hprime : (Ideal.span {(2 : ℤ)}).IsPrime := by
      rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
      exact Int.prime_two
    apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)}) hprime
    · rw [(P_monic (k + 1)).leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro n hn
      rw [degree_eq_natDegree (P_monic (k + 1)).ne_zero, P_natDegree] at hn
      rw [Ideal.mem_span_singleton]
      exact two_dvd_P_coeff (k + 1) n (WithBot.coe_lt_coe.mp hn)
    · rw [degree_eq_natDegree (P_monic (k + 1)).ne_zero, P_natDegree]
      exact WithBot.coe_lt_coe.mpr (Nat.two_pow_pos (k + 1))
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, P_coeff_zero]
      split_ifs <;> norm_num
    · exact (P_monic (k + 1)).isPrimitive

/-- `PQ s` is irreducible over `ℚ` for all `s : ℕ` (including `s = 0`, where `PQ 0 = X`). -/
theorem PQ_irreducible (s : ℕ) : Irreducible (PQ s) := by
  cases s with
  | zero =>
    have h0 : PQ 0 = X := by simp [PQ, P]
    rw [h0]
    exact Polynomial.irreducible_X
  | succ k =>
    rw [PQ]
    exact ((P_monic (k + 1)).isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp
      (P_irreducible (k + 1) (by omega))

/-- `u t = (P t).eval 6` (which equals `N_{L/ℚ}(6 - x₀)`). -/
noncomputable def u (t : ℕ) : ℤ := (P t).eval 6

lemma u_zero : u 0 = 6 := by simp [u, P]
lemma u_succ (t : ℕ) : u (t + 1) = (u t) ^ 2 - 2 := P_eval_succ t 6

lemma u_mod_four (t : ℕ) : u t % 4 = 2 := by
  induction t with
  | zero => rw [u_zero]; norm_num
  | succ k ih =>
    rw [u_succ]
    have h : ((u k) ^ 2) % 4 = ((u k % 4) ^ 2) % 4 := by
      rw [sq, sq, Int.mul_emod]
    rw [ih] at h
    omega

noncomputable def w (t : ℕ) : ℤ := u t / 2

lemma u_eq_two_w (t : ℕ) : u t = 2 * w t := by
  have := u_mod_four t; unfold w; omega

lemma w_succ (t : ℕ) : w (t + 1) = 2 * (w t) ^ 2 - 1 := by
  have h1 := u_eq_two_w (t + 1)
  have h0 := u_eq_two_w t
  have hr := u_succ t
  rw [h1, h0] at hr
  nlinarith

lemma w_mod_five (t : ℕ) (ht : 1 ≤ t) : w t % 5 = 2 := by
  cases t with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      have hu1 : u 1 = 34 := by rw [u_succ, u_zero]; norm_num
      change (u 1 / 2) % 5 = 2
      rw [hu1]; norm_num
    | succ m ih =>
      rw [w_succ]
      have hm := ih (by omega)
      have hsq : (w (m + 1) ^ 2) % 5 = ((w (m + 1) % 5) ^ 2) % 5 := by
        rw [sq, sq, Int.mul_emod]
      rw [hm] at hsq
      omega

/-- `u t` is NEVER a square in `ℚ` for any `t ≥ 0`. -/
theorem u_not_rat_square (t : ℕ) (q : ℚ) : q ^ 2 ≠ (u t : ℚ) := by
  intro h
  have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hsq : ((q.num : ℚ)) ^ 2 = (u t : ℚ) * ((q.den : ℚ)) ^ 2 := by
    rw [← hq, mul_pow, h]
  have hint : q.num ^ 2 = u t * (q.den : ℤ) ^ 2 := by exact_mod_cast hsq
  have hcop : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
  have hu4 := u_mod_four t
  have h2a : (2 : ℤ) ∣ q.num := by
    have h2sq : (2 : ℤ) ∣ q.num ^ 2 := by
      rw [hint]; exact dvd_mul_of_dvd_left (by omega) _
    exact Int.prime_two.dvd_of_dvd_pow h2sq
  rcases h2a with ⟨k, hk⟩
  have huw := u_eq_two_w t
  have hwodd : w t % 2 = 1 := by omega
  have h2b : (2 : ℤ) ∣ (q.den : ℤ) := by
    have h2sq : (2 : ℤ) ∣ (q.den : ℤ) ^ 2 := by
      have hmid : 2 * k ^ 2 = w t * (q.den : ℤ) ^ 2 := by
        rw [hk, huw] at hint; linarith
      have : (2 : ℤ) ∣ w t * (q.den : ℤ) ^ 2 := ⟨k ^ 2, hmid.symm⟩
      rcases Int.prime_two.dvd_or_dvd this with hbad | hok
      · omega
      · exact hok
    exact Int.prime_two.dvd_of_dvd_pow h2sq
  have h21 : (2 : ℤ) ∣ 1 := by
    rcases hcop with ⟨x, y, hxy⟩
    rw [← hxy]
    exact dvd_add (dvd_mul_of_dvd_right ⟨k, hk⟩ x) (dvd_mul_of_dvd_right h2b y)
  norm_num at h21

/-- `2 * u t` is NEVER a square in `ℚ` for any `t ≥ 0`. -/
theorem two_u_not_rat_square (t : ℕ) (q : ℚ) : q ^ 2 ≠ (2 * u t : ℚ) := by
  intro h
  have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hsq : ((q.num : ℚ)) ^ 2 = (2 * u t : ℚ) * ((q.den : ℚ)) ^ 2 := by
    rw [← hq, mul_pow, h]
  have hint : q.num ^ 2 = (2 * u t) * (q.den : ℤ) ^ 2 := by exact_mod_cast hsq
  have hcop : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
  have h5mod : (q.num ^ 2) % 5 = ((2 * u t) * (q.den : ℤ) ^ 2) % 5 := congrArg (· % 5) hint
  have h2u5 : (2 * u t) % 5 = 2 ∨ (2 * u t) % 5 = 3 := by
    cases t with
    | zero => left; rw [u_zero]; norm_num
    | succ k =>
      right
      have huw := u_eq_two_w (k + 1)
      have hw5 := w_mod_five (k + 1) (by omega)
      omega
  have h5both : q.num % 5 = 0 ∧ (q.den : ℤ) % 5 = 0 := by
    have ha : (q.num ^ 2) % 5 = ((q.num % 5) ^ 2) % 5 := by rw [sq, sq, Int.mul_emod]
    have hb : ((q.den : ℤ) ^ 2) % 5 = (((q.den : ℤ) % 5) ^ 2) % 5 := by rw [sq, sq, Int.mul_emod]
    have hr : ((2 * u t) * (q.den : ℤ) ^ 2) % 5 =
        (((2 * u t) % 5) * (((q.den : ℤ) ^ 2) % 5)) % 5 := Int.mul_emod _ _ 5
    rw [ha, hr, hb] at h5mod
    have hna : q.num % 5 = 0 ∨ q.num % 5 = 1 ∨ q.num % 5 = 2 ∨ q.num % 5 = 3 ∨ q.num % 5 = 4 := by omega
    have hnb : (q.den : ℤ) % 5 = 0 ∨ (q.den : ℤ) % 5 = 1 ∨ (q.den : ℤ) % 5 = 2 ∨
        (q.den : ℤ) % 5 = 3 ∨ (q.den : ℤ) % 5 = 4 := by omega
    rcases h2u5 with h2u | h2u <;> rw [h2u] at h5mod <;>
      rcases hna with ra | ra | ra | ra | ra <;>
      rcases hnb with rb | rb | rb | rb | rb <;>
      (try exact ⟨ra, rb⟩) <;>
      (rw [ra, rb] at h5mod; norm_num at h5mod)
  have h5a : (5 : ℤ) ∣ q.num := Int.dvd_of_emod_eq_zero h5both.1
  have h5b : (5 : ℤ) ∣ (q.den : ℤ) := Int.dvd_of_emod_eq_zero h5both.2
  have h51 : (5 : ℤ) ∣ 1 := by
    rcases hcop with ⟨x, y, hxy⟩
    rw [← hxy]
    exact dvd_add (dvd_mul_of_dvd_right h5a x) (dvd_mul_of_dvd_right h5b y)
  norm_num at h51

end Erdos1082
