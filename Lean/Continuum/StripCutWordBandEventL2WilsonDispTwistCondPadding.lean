import StripCutWordBandEventL2WilsonDispTwistCondEscape
import StripCutWordBandEventL2WilsonDispTwistCondThreshold
/-! A window of single-slice probes, including the unit, has depth zero at every mesh. -/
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

variable {C₀ : ℕ → Law}

abbrev depths := addZero (fun _ _ : ℕ => (0:ℕ))
abbrev heights := addZero (fun _ : ℕ => (0:ℝ))

lemma depth_null (j : ℕ) : depth depths j = fun _ => 0 := by
  induction j with
  | zero => rfl
  | succ j h => rw [depth,h]; rfl

lemma height_null (j : ℕ) : Reconstruct.height heights j = 0 := by
  induction j with
  | zero => rfl
  | succ j h => rw [Reconstruct.height,h,zero_add]; rfl

lemma final_slot {d : ℕ → ℕ} (e : d = fun _ => 0) (U : Families α R L d)
    (v : ∀ i, Probes α R (L i) (L i) (fun _ => 0)) (j a t : ℕ) :
    addLast U v j (j+1) a t 0 = v a t 0 := by
  subst d
  rw [addLast,if_neg (by omega)]
  rfl

lemma extreme (V : Slices α R L) (j a t : ℕ) :
    Reconstruct.window (withUnit V) (j+1) (j+1) a t 0 = V j a t 0 := by
  rw [Reconstruct.window]
  exact final_slot (depth_null j) _ (V j) j a t

lemma first_slot (V : Slices α R L) (j a t : ℕ) :
    Reconstruct.window (withUnit V) j 0 a t 0 = Mask.empty := by
  induction j with
  | zero => rfl
  | succ j h =>
    rw [Reconstruct.window,addLast,if_pos (Nat.zero_le j)]
    exact h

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
