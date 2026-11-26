import Erdos1082.NonTrilinear
import Erdos1082.Distances

namespace Erdos1082

/-- Infinite counterexample family to Erdős Problem #1082 Part (ii):
for every `t : ℕ`, there exists a finite set `S ⊂ ℝ²` of size `2^(t+3)` with no three points
collinear such that every point in `S` determines at most `|S| / 2 - 1` distinct distances. -/
theorem erdos_1082_part_ii_infinite_counterexamples (t : ℕ) :
    ∃ S : Finset R2,
      S.card = 2 ^ (t + 3) ∧
      NonTrilinear (S : Set R2) ∧
      ∀ x ∈ S, distinctDistancesFrom S x ≤ S.card / 2 - 1 :=
  ⟨A t, A_card t, A_nonTrilinear t, A_pinned_le t⟩

/-- Disproof of the universal form of Erdős Problem #1082 Part (ii). -/
theorem not_erdos_1082_part_ii :
    ¬ (∀ S : Finset R2, NonTrilinear (S : Set R2) →
        ∃ x ∈ S, S.card / 2 ≤ distinctDistancesFrom S x) := by
  intro h
  rcases h (A 0) (A_nonTrilinear 0) with ⟨x, hx, hge⟩
  have hle := A_pinned_le 0 x hx
  have hcard : (A 0).card = 8 := by simpa using A_card 0
  omega

/-- Disproof of the asymptotic / eventually-true form of Erdős Problem #1082 Part (ii):
there is no threshold `N` above which every non-trilinear `n`-point set has a point with
at least `⌊n/2⌋` distinct distances. -/
theorem not_erdos_1082_part_ii_eventually :
    ¬ (∃ N : ℕ, ∀ S : Finset R2, N ≤ S.card → NonTrilinear (S : Set R2) →
        ∃ x ∈ S, S.card / 2 ≤ distinctDistancesFrom S x) := by
  rintro ⟨N, hN⟩
  have hcard : N ≤ (A N).card := by
    rw [A_card N]
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h2 : 2 ^ N ≤ 2 ^ (N + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases hN (A N) hcard (A_nonTrilinear N) with ⟨x, hx, hge⟩
  have hle := A_pinned_le N x hx
  have hpos : 2 ≤ (A N).card := by
    rw [A_card N]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (N + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end Erdos1082
