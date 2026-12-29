import PulseBand
/-!
# The one-step response has a spectral bandwidth independent of the period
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

theorem mixture (e : Continuous K.uncurry) (r : ℝ → G)
    {D : ℝ} {z : J → ℝ} (v : ∀ j, |z j| ≤ D)
    (y : ∀ t, ρ (r t)⁻¹ = Charge.energy z (angle t)) (n : ℕ) :
    Band D (fun t => ∫ x, ∫ a, ∫ w, kernel act K x (kick (r t)⁻¹ a w) * spin ρ M x w
      ∂(iid ν (n+1)) ∂ν ∂(iid μ (n+1))) := by
  let Q := dress (raw act φ ρ) M
  let α := up X G
  have A := dress_cont (raw_cont q c u) b p
  have H := dress_cov (raw_cov q m s d) M
  have h : (Charge.seam (μ.prod ν) ν α Q (fun _ => 1) *
      (Charge.step (μ.prod ν) α Q 1)^n).PosSemidef :=
    psd (step_pos _ A _) (seam_pos _ _ A up_cont .one)
      (seam_commute _ A H _ up_cont continuous_const) _
  have a (t : ℝ) := identity μ ν q c m s d u b p e (r t) n
  dsimp only at a
  simp_rw [← a,y,repeat_energy]
  exact from_matrix h (fun i => v i.2)

#print axioms mixture

end Pulse
end YMCS.Torus.WilsonLoop.Time
