import UniformScalar
import PriceEquivalent

/-! Canonical subtraction and the small-box criterion for uniqueness.
Only unmarked real partition functions occur in this statement. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.ObservationGrid

theorem canonical_profiles (k : ℤ) : CanonicalPrices k :=
  canonical (subsequential_partition k) (surface k)

theorem partition_iff {g R b : ℝ} (k : ℤ) (p : 0 < g) (q : 0 < R) (v : 0 < b)
    {S : Set Period} (u : S ⊆ smallBoxes b) (h : smallBoxes b ⊆ closure S) :
    PartitionLimit k ↔ SimpleTest g k R S := criterion (canonical_profiles k) p q v u h

theorem countable_criterion {g R b : ℝ} (k : ℤ) (p : 0 < g) (q : 0 < R) (v : 0 < b) :
    ∃ S : Set Period, S.Countable ∧ S ⊆ smallBoxes b ∧ smallBoxes b ⊆ closure S ∧
      (PartitionLimit k ↔ SimpleTest g k R S) := countable_test (canonical_profiles k) p q v

end YMCS.Descent
