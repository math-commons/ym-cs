import StripCutWordBandEventL2WilsonDispTwistBlockCompare
/-! A single surviving label gives the same strictly positive mean at every translated origin. -/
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
namespace Block
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {o : Fin 2}
open Conditional
variable {M : ℕ} {u r s : ℝ}

def amplitude (c : ℝ) := (8*c^2)^2/2

lemma amplitude_pos (p : 0 < c) : 0 < amplitude c := by unfold amplitude; positivity

theorem mean_at_all (w : Scales α R g L ψ φ) (p : 0 < c)
    (h : Conditional.Survives g k α R L P Q Z ψ φ i c) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ (o : Fin 2)
      (x : Plane.Base (spatialShape α R (L (φ a)) (ψ t))),
      2*amplitude c ≤ response (stripLaw g k α R (L (φ a)) (ψ t) x o
        (2^Conditional.index α R (Z i) (ψ t))) (edgeScale α R P Q i (ψ t) o) := by
  unfold Conditional.Survives at h
  filter_upwards [h] with a f
  filter_upwards [f] with t e
  intro o x
  let d := 2^Conditional.index α R (Z i) (ψ t)
  let n := edgeScale α R P Q i (ψ t) o
  rw [same_base w k a t x (0,0) o d]
  have l : d ≤ ticksAt α R (Z i) (ψ t) := (bracket _ _ _ _).1
  haveI := probe_probability w k a t o d
  have y := profile_lower (μ:=probeLaw g k α R L ψ φ a t o d) n (-16*Real.log (8*c^2))
  rw [show -(-16*Real.log (8*c^2)/16) = Real.log (8*c^2) by ring,Real.exp_log
    (by positivity)] at y
  refine le_trans ?_ y
  rw [show 2*amplitude c = (8*c^2)*(8*c^2) by unfold amplitude; ring]
  exact mul_le_mul_of_nonneg_left (e o d (by omega)) (by positivity)

end Block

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
