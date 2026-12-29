import TrackIntegrate
/-!
# Separate constant spin maps from bounded spatial multipliers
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

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [T2Space X] (μ : Measure X) [IsProbabilityMeasure μ]
    {Q : X → Matrix I J ℂ} {M : X → Mat J} {f : X → ℂ}

def dye (μ : Measure X) (Q : X → Matrix I J ℂ) (M : X → Mat J) (f : X → ℂ) :=
  ∫ x, f x • wrap Q M x ∂μ

omit [SecondCountableTopology X] [T2Space X] in
lemma control (y : Continuous Q) (b : Continuous M) (p : ∀ x, (M x).PosSemidef)
    (h : Continuous f) (r : ∀ x, ‖f x‖ ≤ 1) :
    Covers (sumStep μ Q M) (dye μ Q M f) :=
  painted μ ((y.matrix_mul b).matrix_mul y.matrix_conjTranspose)
    (fun x => (p x).mul_mul_conjTranspose_same _) h r

variable [DecidableEq I] {L R : Mat J}
include q c u
omit [IsTopologicalGroup G] in
lemma move_both (l : ∀ g, Commute L (ρ g)) (r : ∀ g, Commute R (ρ g))
    (b : Continuous M) (h : Continuous f) :
    let P := image ν act φ ρ
    sumStep μ P (fun x => f x • (L * M x * R)) =
      repeatMat I L * dye μ P M f * repeatMat I R := by
  let P := image ν act φ ρ
  have y : Continuous P := image_cont ν q c u
  have t : Continuous (fun x => f x • wrap P M x) :=
    h.smul ((y.matrix_mul b).matrix_mul y.matrix_conjTranspose)
  dsimp only
  unfold dye sumStep
  rw [← Strip.mean_sandwich (intm μ t)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [wrap,P,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,move_adj ν q c u r]
  rw [← Matrix.mul_assoc (repeatMat I L),move ν q c u l,Matrix.mul_assoc]

#print axioms control
#print axioms move_both

end Track
end YMCS.Torus.WilsonLoop.Time
