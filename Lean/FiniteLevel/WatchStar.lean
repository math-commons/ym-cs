import WatchChain
import CellInversion
/-!
# Adjoints of the projected steps amount to conjugating a slice test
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {X G : Type} [Group X] [Group G] [TopologicalSpace X] [TopologicalSpace G]
    [IsTopologicalGroup X] [IsTopologicalGroup G] [CompactSpace X] [CompactSpace G]
    [MeasurableSpace X] [MeasurableSpace G] [BorelSpace X] [BorelSpace G]
    [SecondCountableTopology X] [SecondCountableTopology G]
    (μ : Measure X) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ}
variable {Q : X × G → Matrix I J ℂ} {u v : X → ℂ}

variable [μ.IsHaarMeasure] [ν.IsHaarMeasure]
variable (a : Continuous Q)
include a
omit [SecondCountableTopology X]

lemma step_star (l : Continuous u) (g : G) :
    (sliceStep μ ν Q u g)ᴴ = sliceStep μ ν Q (fun x => conj (u x)) g⁻¹ := by
  have h := piece_cont a l g
  rw [sliceStep,sliceStep,← Strip.mean_adj (intm _ h) (intm _ h.matrix_conjTranspose),
    ← integral_mul_left_eq_self (piece Q (fun x => conj (u x)) g⁻¹) (up X G g)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [piece,panel,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,
    map_inv,inv_mul_cancel_left]
  simp only [up_apply,Complex.star_def]

lemma observed_star (l : Continuous u) :
    (observed μ ν Q u)ᴴ = observed μ ν Q (fun x => conj (u x)) := by
  haveI : ν.IsInvInvariant := ⟨(Strip.inverse_law (ν:=ν)).map_eq⟩
  have y := step_cont μ ν a l
  rw [observed,observed,← Strip.mean_adj (intm _ y) (intm _ y.matrix_conjTranspose)]
  simp_rw [step_star μ ν a l]
  exact integral_inv_eq_self _ _

#print axioms step_star
#print axioms observed_star

end Watch
end YMCS.Torus.WilsonLoop.Time
