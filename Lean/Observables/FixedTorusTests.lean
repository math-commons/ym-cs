import FixedTorusFields

/-!
# Centered products, contact responses and scheduled cube estimates
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Torus.Continuum
open Filter Topology
variable {g₂ R : ℝ} {n : ℕ} (hg : 0 < g₂) (k : ℤ) (hR : 0 < R) (p : Fin n → Label)

open Marked Marked.XJ Marked.XJ.Match Marked.XJ.Match.Cross.Gram.Board

theorem centered_products : SeparatedProducts k.natAbs :=
  (Orbit.centered_criterion k one_pos one_pos).mp (fixed_torus_limit one_pos k one_pos)

theorem contact_limits : ContactTarget k.natAbs :=
  (contact_criterion k one_pos one_pos).mp (fixed_torus_limit one_pos k one_pos)

theorem scheduled_limits {B : Set Period} {D : ∀ n, Set (Locations n)}
    (b : BoxList B) (d : SampleLists D) {δ : ℝ} (p : 0 < δ) :
    CloverBound k.natAbs δ ∧ ScheduledLimits k.natAbs δ B D :=
  (clover_construction k one_pos one_pos b d p).mp (fixed_torus_limit one_pos k one_pos)

theorem scheduled_bound {δ : ℝ} (p : 0 < δ) : CloverBound k.natAbs δ := by
  obtain ⟨_,b⟩ := boxes_exist
  obtain ⟨_,d⟩ := sample_lists_exist
  exact (scheduled_limits k b d p).1

theorem physical_compact : PhysicalCompact k :=
  (clover_compactness k one_pos).mpr (scheduled_bound k one_pos)

theorem ratio_limits {B : Set Period} {D : ∀ n, Set (Locations n)}
    (b : BoxList B) (d : SampleLists D) {δ : ℝ} (p : 0 < δ) {q : ℕ} (hq : 0 < q) :
    (FixedPairs k.natAbs δ ∧ RelativeTwins k.natAbs δ (1/(q:ℝ))) ∧
      ThreeLimits k.natAbs δ B D :=
  (ratio_construction k one_pos one_pos b d p hq).mp (fixed_torus_limit one_pos k one_pos)

#print axioms centered_products
#print axioms contact_limits
#print axioms scheduled_limits
#print axioms scheduled_bound
#print axioms physical_compact
#print axioms ratio_limits

end YMCS.Torus.Continuum
