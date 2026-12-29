import LoopTimeChargeFeature
/-!
# Averaging a translated final row commutes with the untwisted transfer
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {X G : Type} [Group X] [Group G]
    [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {α : G →* X} {Q : X → Matrix I J ℂ}

variable (a : Continuous Q) (p : Covariant α Q)
include a p

lemma commute (g : G) : Commute (step μ α Q g) (step μ α Q 1) := by
  have k (x y : X) : panel α Q g x * panel α Q 1 (α g*y) =
      panel α Q 1 x * panel α Q g y := by
    simp only [panel,map_one,one_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (Q (α g*x))ᴴ,p g x y]
  have e (x : X) : panel α Q g x * step μ α Q 1 = panel α Q 1 x * step μ α Q g := by
    rw [step,step,← left μ _ (panel_cont a _ _),← left μ _ (panel_cont a _ _),
      ← integral_mul_left_eq_self (fun y => panel α Q g x * panel α Q 1 y) (α g)]
    simp_rw [k x]
  change step μ α Q g * step μ α Q 1 = step μ α Q 1 * step μ α Q g
  have r (g t : G) : step μ α Q g * step μ α Q t =
      ∫ x, panel α Q g x * step μ α Q t ∂μ :=
    (right μ _ (panel_cont a _ _)).symm
  rw [r,r 1 g]
  simp_rw [e]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

lemma seam_commute (h : Continuous α) {f : G → ℂ} (u : Continuous f) :
    Commute (step μ α Q 1) (seam μ ν α Q f) := by
  let T := step μ α Q 1
  change T * seam μ ν α Q f = seam μ ν α Q f * T
  rw [seam,← left ν T (seam_cont μ h a u),← right ν T (seam_cont μ h a u)]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only [T]
  rw [mul_smul_comm,smul_mul_assoc,(commute μ a p g).eq]

end Charge

#print axioms Charge.commute
#print axioms Charge.seam_commute

end YMCS.Torus.WilsonLoop.Time
