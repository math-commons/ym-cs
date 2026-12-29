import TrackWeights
import WeaveFee
/-!
# Trace domination for all bounded spatial histories with intertwining spin endpoints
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

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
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

variable {M : X → Mat J} {L R : Fin (n+1) → Mat J} {f : Fin (n+1) → X → ℂ}

def insertions (L R : Fin (n+1) → Mat J) (M : X → Mat J) (f : Fin (n+1) → X → ℂ)
    (i : Fin (n+1)) (x : X) := f i x • (L i * M x * R i)

theorem bound [T2Space X] (b : Continuous M) (p : ∀ x, (M x).PosSemidef)
    (l : ∀ i g, Commute (L i) (ρ g)) (r : ∀ i g, Commute (R i) (ρ g))
    (h : ∀ i, Continuous (f i)) (v : ∀ i x, ‖f i x‖ ≤ 1) :
    ‖sumLoop ν μ act K ρ (insertions L R M f)‖ ≤
    cost L R * ‖sumLoop ν μ act K ρ (fun _ : Fin (n+1) => M)‖ := by
  have a (i) : Continuous (insertions L R M f i) :=
    (h i).smul ((continuous_const.matrix_mul b).matrix_mul continuous_const)
  rw [reduction ν q c u m s d k μ a,
    reduction ν q c u m s d k μ (B:=fun _ : Fin (n+1) => M) (fun _ => b)]
  let Q := image ν act φ ρ
  have y : Continuous Q := image_cont ν q c u
  have g : (sumStep μ Q M).PosSemidef :=
    average_pos μ ((y.matrix_mul b).matrix_mul y.matrix_conjTranspose)
      (fun x => (p x).mul_mul_conjTranspose_same _)
  have w (i) : sumStep μ (image ν act φ ρ) (insertions L R M f i) =
      repeatMat I (L i) * dye μ Q M (f i) * repeatMat I (R i) :=
    move_both ν q c u μ (l i) (r i) b (h i)
  simp_rw [w]
  exact estimate_cost g L R _ (fun i => control μ y b p (h i) (v i))

#print axioms bound

end Track
end YMCS.Torus.WilsonLoop.Time
