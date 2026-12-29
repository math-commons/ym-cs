import PulseExpand
import PulseArrange
/-!
# A single temporal variation produces a positive trace times the prescribed rotation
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

namespace Pulse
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
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] {n : ℕ}
variable [DecidableEq I] [DecidableEq J]
    {act : G → X → X} {K : X → X → ℂ}
    {φ : I → X → ℂ} {ρ : G → Mat J} {M : X → Mat J}

variable (q : Rotation G J ρ) (c : Continuous act.uncurry)
    (m : ∀ a b x, act (a*b) x = act a (act b x))
    (s : ∀ a y x, K (act a y) (act a x) = K y x)
    (d : ∀ x y, K x y = ∑ i, conj (φ i x) * φ i y) (u : ∀ i, Continuous (φ i))
    (b : Continuous M) (p : ∀ x, (M x).PosSemidef)
include q c m s d u b p

variable [ν.IsMulRightInvariant]

theorem identity (e : Continuous K.uncurry) (r : G) (n : ℕ) :
    let Q := dress (raw act φ ρ) M
    trace (Charge.seam (μ.prod ν) ν (up X G) Q (fun _ => 1) *
      (Charge.step (μ.prod ν) (up X G) Q 1)^n * repeatMat I (ρ r⁻¹)) =
    ∫ x, ∫ a, ∫ v, kernel act K x (kick r⁻¹ a v) * spin ρ M x v
      ∂(iid ν (n+1)) ∂ν ∂(iid μ (n+1)) := by
  dsimp only
  rw [expansion μ ν q c m s d u b p]
  exact swap_row μ ν (K:=kernel act K) (D:=spin ρ M) (kernel_cont c e) (spin_cont q b) r

#print axioms identity

end Pulse
end YMCS.Torus.WilsonLoop.Time
