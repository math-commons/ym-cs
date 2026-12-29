import LevelSlopeAll
import LevelSlopeReady
/-!
# Keeping a variable fraction of the quadratic allowance
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Tariff
open Quantity
open Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
variable (T : Terms ι α E r)
open scoped Ring
variable [Fintype α]

variable {x : ℝ}
lemma row_scaled (p : 0 < x) (small : ∀ i, row T i ≤ x/1048576)
    (G : Finset (Owners T)) (e : ι) :
    (∑ w ∈ G with e ∈ T.S w.1, ((T.S w.1).card : ℝ)*(cost T w/x)) ≤ 1 := by
  simp_rw [← mul_div_assoc]
  rw [← sum_div,div_le_iff₀ p,one_mul,sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ G) ?_) ?_
  · intro w _ _
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (cost_nn T w)
    · exact le_rfl
  rw [Weak.count]
  linarith [small e]

lemma root_scaled (p : 0 < x) (small : ∀ i, row T i ≤ x/1048576)
    (G : Finset (Owners T)) (e : ι) :
    (∑ w ∈ G with e ∈ T.S w.1, cost T w/x) ≤ 1 := by
  refine le_trans ?_ (row_scaled T p small G e)
  apply sum_le_sum
  intro w _
  have h : 1 ≤ ((T.S w.1).card : ℝ) := by
    exact_mod_cast (T.some w.1).card_pos
  exact le_mul_of_one_le_left (div_nonneg (cost_nn _ _) p.le) h

#print axioms row_scaled
#print axioms root_scaled

end Tariff

end YMCS.Level.PureGuard
