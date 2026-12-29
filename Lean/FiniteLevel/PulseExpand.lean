import PulseRead
/-!
# The integrated one-step rotation before changing the temporal links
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

lemma slice_mean (r g : G) (n : ℕ) :
    (∫ z, trace (circle 1 (up X G) (dress (raw act φ ρ) M) g z * repeatMat I (ρ r⁻¹))
      ∂(iid (μ.prod ν) (n+1))) =
    ∫ x, ∫ h, kernel act K x (between h g) * spin ρ M x (kick r (h 0) (between h g))
      ∂(iid ν (n+1)) ∂(iid μ (n+1)) := by
  have a := dress_cont (raw_cont q c u) b p
  rw [pair_mean μ ν ((circle_cont _ a _ _).matrix_mul continuous_const).matrix_trace]
  simp_rw [joined_eq _ _ _ _ _ p,joined_raw q m s d]

lemma expansion (r : G) (n : ℕ) :
    let Q := dress (raw act φ ρ) M
    trace (Charge.seam (μ.prod ν) ν (up X G) Q (fun _ => 1) *
      (Charge.step (μ.prod ν) (up X G) Q 1)^n * repeatMat I (ρ r⁻¹)) =
    ∫ g, ∫ x, ∫ h, kernel act K x (between h g) *
      spin ρ M x (kick r (h 0) (between h g))
      ∂(iid ν (n+1)) ∂(iid μ (n+1)) ∂ν := by
  dsimp only
  rw [← one_step _ _ _ (dress_cont (raw_cont q c u) b p) up_cont continuous_const]
  simp_rw [slice_mean μ ν q c m s d u b p,one_mul]

#print axioms slice_mean
#print axioms expansion

end Pulse
end YMCS.Torus.WilsonLoop.Time
