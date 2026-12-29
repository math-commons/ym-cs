import StripCutWordBandEventL2WilsonDispTwistThermalProfile
/-! Only two fixed masks need to pass through the auxiliary approximation limit. -/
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
namespace Thermal
open Conditional Block Fisher
variable {k : ℤ}

variable {A B l : ℕ}
variable {q : SliceSpace A B → SU} {V : SU} {u : ℝ}
variable {p : ℕ → Site (Conditional.box A B m l) × Axis}

def Drop (β : ℝ) (k : ℤ) (m l : ℕ) (b : Measurable q) (d n : ℕ)
    (V : SU) (u : ℝ) (j : ℕ) :=
  3*u/4 ≤ approxMark β k j (mask b n 1) m l ∧
  approxMark β k j (mask b n (V^d)) m l ≤ u/4

theorem persistence (g : 0 ≤ β) (b : Measurable q) (y : 0 < u)
    (s : Fisher.Signal (Conditional.marginal β k m l q) d n u C V) :
    ∀ᶠ j in atTop, Drop β k m l b d n V u j := by
  have a : 0 ≤ movedMean (Conditional.marginal β k m l q) n (V^d)⁻¹ :=
    integral_nonneg fun _ => (exp_pos _).le
  have a₁ := (mean_limit g k m l b n 1).eventually
    (lt_mem_nhds (by linarith only [s.baseline,y] :
      3*u/4 < movedMean (Conditional.marginal β k m l q) n 1))
  have a₂ := (mean_limit g k m l b n (V^d)).eventually
    (gt_mem_nhds (by linarith only [a,s.quiet,y] :
        movedMean (Conditional.marginal β k m l q) n (V^d) < u/4))
  filter_upwards [a₁,a₂] with j x z
  exact ⟨x.le,z.le⟩

end Thermal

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
