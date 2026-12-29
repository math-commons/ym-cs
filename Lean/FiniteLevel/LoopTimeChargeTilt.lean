import LoopTimeChargeArrange
/-!
# A finite transfer identity for a charged insertion and a twisted plaquette action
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


variable [ν.IsMulRightInvariant] {f : G → ℂ}

lemma tilted (v : Continuous f) (e : Continuous K.uncurry)
    (r : G) {t : ℂ} (w : ∀ g, t * f g = f (r^(n+1)*g)) :
    let Q := dress (raw act φ ρ) M
    t * trace (seam (μ.prod ν) ν (up X G) Q f *
      chain (step (μ.prod ν) (up X G) Q 1) (repeatMat I (ρ r⁻¹)) n) =
    ∫ x, ∫ a, ∫ y, f (closing a y) * (kernel act K x (twist r⁻¹ (follow a y) y) *
      spin ρ M x y) ∂(iid ν (n+1)) ∂ν ∂(iid μ (n+1)) := by
  dsimp only
  rw [expand μ ν q c m s d u b p v]
  exact arrange μ ν v (K:=kernel act K) (D:=spin ρ M)
    (kernel_cont c e) (spin_cont q b) r w

end Charge

#print axioms Charge.tilted

end YMCS.Torus.WilsonLoop.Time
