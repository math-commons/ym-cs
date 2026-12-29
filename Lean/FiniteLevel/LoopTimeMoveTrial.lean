import LoopTimeSquareFlow
/-!
# Transport of trial vectors by time translation
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

open CommonTime
variable [CompleteSpace E]

lemma average_commute (r t : ℝ≥0) (x : E) :
    average A r (A.T t x) = (reduced A).T t (average A r x) := by
  rw [average,average,ContinuousLinearMap.map_smul_of_tower,primitive,primitive,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((orbit_regularity A x).intervalIntegrable _ _)]
  apply congrArg ((r:ℝ)⁻¹ • ·)
  exact intervalIntegral.integral_congr fun s _ => by
    simp only [traceOrbit,← commute_projection,← (reduced A).law,add_comm t]

lemma trial_commute (t : ℝ≥0) (x : E) :
    trial A (A.T t x) = (reduced A).T t (trial A x) := by
  rw [trial,average_commute,commute,trial]

lemma image_commute (t : ℝ≥0) (x : E) :
    imageTrial A (A.T t x) = (reduced A).T t (imageTrial A x) := by
  rw [imageTrial,← commute_projection,commute,commute,imageTrial]

lemma trial_continuous : Continuous (trial A) := by
  exact (meanMap A 1).continuous.sub (((reduced A).T 1).continuous.comp (meanMap A 1).continuous)

omit [CompleteSpace E] in
lemma full_continuous : Continuous (unprojected A) := by
  have h : Continuous (delta A) := continuous_id.sub (A.T 1).continuous
  exact h.comp h

def FullTest (μ : ℝ) (x : E) : Prop := μ^2 * ‖trial A x‖^2 ≤ ‖unprojected A x‖^2

lemma full_closed (μ : ℝ) : IsClosed {x | FullTest A μ x} :=
  isClosed_le (continuous_const.mul ((trial_continuous A).norm.pow 2))
    ((full_continuous A).norm.pow 2)

lemma full_shift {μ : ℝ} {x : E} (u : ∀ t : ℝ≥0, 0 < t → FullTest A μ (A.T t x)) :
    Squared (reduced A) μ (trial A x) (imageTrial A x) := by
  intro t p
  have v := u t p
  rw [FullTest,derivative_clean A _ |>.mpr (in_support A p x),trial_commute,image_commute] at v
  exact v

lemma full_of_gap {μ : ℝ} (p : 0 < μ) (g : Gap (reduced A) μ) (x : E) : FullTest A μ x := by
  rw [FullTest,derivative_defect]
  exact ((gap_iff_squared A p).mp g _ _ (trial_graph A x) (delta_excited _ _)).trans
    (le_add_of_nonneg_right measureReal_nonneg)

end Transfer

#print axioms Transfer.average_commute
#print axioms Transfer.trial_commute
#print axioms Transfer.image_commute
#print axioms Transfer.trial_continuous
#print axioms Transfer.full_continuous
#print axioms Transfer.full_closed
#print axioms Transfer.full_shift
#print axioms Transfer.full_of_gap

end YMCS.Torus.WilsonLoop.Time
