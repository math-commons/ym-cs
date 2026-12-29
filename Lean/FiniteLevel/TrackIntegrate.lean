import TrackTemporal
import TrackMove
/-!
# Exact trace after integrating in both time and space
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

def wrap (Q : X → Matrix I J ℂ) (B : X → Mat J) (x : X) :=
  Q x * B x * (Q x)ᴴ

def sumStep (Q : X → Matrix I J ℂ) (B : X → Mat J) := ∫ x, wrap Q B x ∂μ

def sumLoop (act : G → X → X) (K : X → X → ℂ) (ρ : G → Mat J)
    (B : Fin (n+1) → X → Mat J) :=
  ∫ x, ∫ v, kernel act K x v *
    trace (Bridge.product (fun i => ρ (v i)⁻¹ * B i (x i))) ∂(iid ν (n+1)) ∂(iid μ (n+1))

lemma reduction [T2Space X] {B : Fin (n+1) → X → Mat J} (b : ∀ i, Continuous (B i)) :
    sumLoop ν μ act K ρ B =
    trace (rprod (fun i => sumStep μ (image ν act φ ρ) (B i))) := by
  let Q := image ν act φ ρ
  have y : Continuous Q := image_cont ν q c u
  have a (i) : Continuous (wrap Q (B i)) :=
    (y.matrix_mul (b i)).matrix_mul y.matrix_conjTranspose
  refine Eq.trans ?_ (tr_average μ a)
  exact integral_congr_ae (Eventually.of_forall fun x =>
    temporal ν q c u m s d k x (fun i => B i (x i)))

#print axioms reduction

end Track
end YMCS.Torus.WilsonLoop.Time
