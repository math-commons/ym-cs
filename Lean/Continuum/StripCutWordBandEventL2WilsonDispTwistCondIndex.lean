import StripCutWordBandEventL2WilsonDispTwistThin
import StripCutWordBandEventL2WilsonDispTwistCondRare
/-! A single predetermined dyadic strip length, independent of level, signal and volume. -/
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
namespace Conditional
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}


def index (α : ℕ → ℝ) (R z : ℝ) (t : ℕ) := Nat.log 2 (ticksAt α R z t)

lemma bracket (α : ℕ → ℝ) (R z : ℝ) (t : ℕ) :
    2 ^ index α R z t ≤ ticksAt α R z t ∧
      ticksAt α R z t < 2 * 2 ^ index α R z t := by
  have e := Nat.lt_pow_succ_log_self (show 1 < (2 : ℕ) by decide) (ticksAt α R z t)
  rw [pow_succ'] at e
  exact ⟨Nat.pow_log_le_self _ (positive_ticks _ _ _ _).ne',e⟩

theorem fixed_width (w : Scales α R g L ψ φ) (u : 0 < z) :
    ∀ᶠ t in atTop, Torus.beta g (α (ψ t)) ≤ budget R g z * ((2^index α R z (ψ t):ℕ):ℝ) := by
  have f := (reading_limit w.pos w.mesh w.length u).eventually
    (lt_mem_nhds (show z/2 < z by linarith))
  filter_upwards [w.mono.tendsto_atTop.eventually f] with t b
  exact afford_length w.length w.coupling u (w.pos _) b (bracket α R z (ψ t)).2

end Conditional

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
