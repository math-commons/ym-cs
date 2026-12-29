import StripCutWordBandEventL2WilsonDispTwistMesh
import StripCutWordBandEventL2WilsonDispTwistMarginal
/-! The inverse three-halves power law for the perimeter damping holds unconditionally at level zero when the dyadic run fits. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
open Spatial
variable {A : ℕ}

theorem cutoff (g : 0 ≤ β) (s : 0 ≤ K) (b : β ≤ K*((2^j:ℕ):ℝ))
    (u : 2^j ≤ r) (v : r < A) (m n : ℕ)
    {E : Finset (Plane.Edge (dim 1 A A))} (q : E.Nonempty) :
    price K * damping (law β 0 A A m n) r E ≤ response Torus.haar E.card := by
  letI := law_probability g 0 A A m n
  obtain ⟨e,_,f⟩ := universal_edge (μ₀:=law β 0 A A m n) r q
  obtain ⟨x,h⟩ := f (2^j) (by omega)
  exact (mul_le_mul_of_nonneg_left h (price_pos K).le).trans
    (law_bound g s b (u.trans_lt v) m n x e.2 E.card)

theorem cubic_loss (g : 0 ≤ β) (s : 0 ≤ K) (b : β ≤ K*((2^j:ℕ):ℝ))
    (u : 2^j ≤ r) (v : r < A) (m n : ℕ)
    {E : Finset (Plane.Edge (dim 1 A A))} (q : E.Nonempty) :
    scale3 E.card * (price K * damping (law β 0 A A m n) r E) ≤ 2*(256:ℝ)^3 :=
  (mul_le_mul_of_nonneg_left (cutoff g s b u v m n q) (scale3_nn _)).trans (haar_profile _)

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
