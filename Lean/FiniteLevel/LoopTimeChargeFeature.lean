import LoopTimeChargeIntegral
/-!
# A gauge-equivariant row represented by rectangular matrix features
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
variable {G X : Type} [Group G] [Group X]
variable [MeasurableSpace X] [MeasurableSpace G] (μ : Measure X) (ν : Measure G)
variable (α : G →* X) (Q : X → Matrix I J ℂ)

def Covariant : Prop := ∀ g x y, (Q (α g*x))ᴴ * Q (α g*y) = (Q x)ᴴ * Q y

def panel (g : G) (x : X) := Q x * (Q (α g*x))ᴴ

def step (g : G) := ∫ x, panel α Q g x ∂μ


def seam (f : G → ℂ) := ∫ g, f g • step μ α Q g ∂ν

variable [TopologicalSpace G] [TopologicalSpace X] [IsTopologicalGroup X]
variable {α Q} (h : Continuous α) (a : Continuous Q)
include a
omit [Fintype I] [TopologicalSpace G] [MeasurableSpace G] [MeasurableSpace X] in
lemma panel_cont (α : G →* X) (g : G) : Continuous (panel α Q g) :=
  a.matrix_mul (a.comp (continuous_const.mul continuous_id)).matrix_conjTranspose

include h in
omit [Fintype I] [MeasurableSpace G] [MeasurableSpace X] in
lemma panel_joint : Continuous (Function.uncurry (panel α Q)) :=
  (a.comp continuous_snd).matrix_mul
    (a.comp ((h.comp continuous_fst).mul continuous_snd)).matrix_conjTranspose

variable [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]

include h in
omit [MeasurableSpace G] in
lemma step_cont [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] : Continuous (step μ α Q) :=
  smooth μ (panel_joint h a)

omit [MeasurableSpace G] [TopologicalSpace G] in
lemma step_pos (α : G →* X) : (step μ α Q 1).PosSemidef := by
  refine average_pos μ (panel_cont a α 1) (fun x => ?_)
  rw [panel,map_one,one_mul]
  exact posSemidef_self_mul_conjTranspose _

include h in
omit [MeasurableSpace G] in
lemma seam_cont [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] {f : G → ℂ} (u : Continuous f) : Continuous (fun g => f g • step μ α Q g) :=
  u.smul (step_cont μ h a)

end Charge

#print axioms Charge.panel_cont
#print axioms Charge.panel_joint
#print axioms Charge.step_cont
#print axioms Charge.step_pos
#print axioms Charge.seam_cont

end YMCS.Torus.WilsonLoop.Time
