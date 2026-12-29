import StripCutWordBandEventL2WilsonDispTwistPrefix
/-! The path deformation is a composition of shears in reverse order. It preserves product Haar exactly. -/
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
variable {p : ℕ → I} {V : SU}

variable [DecidableEq I]

def bend (p : ℕ → I) (V : SU) : ℕ → (I → SU) → I → SU
  | 0 => id
  | m+1 => bend p V m ∘ pivot (p m) (turn p V m)

lemma bend_cont (p : ℕ → I) (V : SU) (m : ℕ) : Continuous (bend p V m) := by
  induction m with
  | zero => exact continuous_id
  | succ m ih => exact ih.comp (pivot_cont _ (turn_cont p V m))

lemma bend_away (V : SU) (U : I → SU) {e : I} (h : ∀ j < m, p j ≠ e) :
    bend p V m U e = U e := by
  induction m generalizing U with
  | zero => rfl
  | succ m ih =>
    rw [bend,comp_apply,ih _ (fun j l => h j (by omega))]
    exact update_of_ne (h m (by omega)).symm _ _

theorem bend_integral [Fintype I] (h : Simple p m) (V : SU) (f : (I → SU) → ℝ)
    (a : Continuous f) :
    (∫ U, f (bend p V m U) ∂priorI I) = ∫ U, f U ∂priorI I := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (pivot_integral _ (turn_cont p V m) (turn_free h V) _
      (a.comp (bend_cont p V m))).trans (ih (h.cut (by omega)))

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
