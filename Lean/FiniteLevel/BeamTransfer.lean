import BeamSteps
/-!
# One common positive matrix for all endpoint separations before removing the cutoff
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


variable {X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν]
    {act : G → X → X} {K : X → X → ℂ}
    {φ : I → X → ℂ} {ρ : G → Mat J}
variable (q : Rotation G J ρ) (c : Continuous act.uncurry) (u : ∀ i, Continuous (φ i))

variable [ν.IsHaarMeasure] [SecondCountableTopology G]
variable (m : ∀ a b x, act (a*b) x = act a (act b x))
    (s : ∀ a y x, K (act a y) (act a x) = K y x)
    (d : ∀ y x, K y x = ∑ i, conj (φ i y) * φ i x)
    (k : Continuous K.uncurry)
include q c u m s d k

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ] [DecidableEq I] [DecidableEq J] {n : ℕ}

variable {M : X → Mat J} (b : Continuous M) {V : Mat J}
    (l : ∀ g, Commute V (ρ g)) (r : ∀ g, Commute Vᴴ (ρ g))
    (p : Bool) (t : Aux.T n)
include b l r

lemma represent {n : ℕ} [T2Space X] (a : ∀ x, (M x).PosSemidef) :
    ∃ A : Mat (I × J), A.PosSemidef ∧ ∀ t : Aux.T n,
      sumLoop ν μ act K ρ (markedSteps V p t M) =
        pair A (repeatMat I V) (repeatMat I V)ᴴ (delay p t) (n+1-delay p t) := by
  let Q := image ν act φ ρ
  have y : Continuous Q := image_cont ν q c u
  refine ⟨sumStep μ Q M,average_pos μ ((y.matrix_mul b).matrix_mul y.matrix_conjTranspose)
    (fun x => (a x).mul_mul_conjTranspose_same _),?_⟩
  intro t
  rw [reduction ν q c u m s d k μ (marked_cont V p t b)]
  have w (i) : sumStep μ (image ν act φ ρ) (markedSteps V p t M i) =
      repeatMat I (before p 0 V i) * sumStep μ Q M * repeatMat I (after p 0 t V Vᴴ i) := by
    simpa only [dye,sumStep,one_smul,Q] using!
      move_both ν q c u μ (fun g => start_comm p 0 i (l g))
        (fun g => stop_comm p 0 t i (l g) (r g)) b (f:=fun _ => 1) continuous_const
  simp_rw [w]
  exact summed V p t _

#print axioms represent

end Beam
end YMCS.Torus.WilsonLoop.Time
