import StripCutWordBandEventL2WilsonDispTwistFisherCompose
/-! The Hellinger cost cannot disappear on finer and finer dyadic roots. -/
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
namespace Fisher
open Conditional Block
variable {k : ℤ}

variable {p : ℕ → Site N × Axis} {a : Axis} {V : SU}
variable {F H : Field N → ℝ} {L : Field N → SU} {μ : Measure SU}
variable {T S : Field N → Field N} {u : ℝ}
variable {A : SU → Field N → Field N}

structure ActionOK (A : SU → Field N → Field N) : Prop where
  preserve : ∀ V, MeasurePreserving (A V) (prior N) (prior N)
  twice : ∀ V, A (V^2) = A V ∘ A V
  unit : A 1 = id

lemma rail_action (s : Simple p d) : ActionOK (fun V => bend p V d) :=
  ⟨preserve_bend s,fun V => by rw [sq]; exact bend_comp s V V (Commute.refl _),bend_id s⟩

lemma link_action (s : Simple p (j+1)) : ActionOK (fun V => stepTurn p V j) := by
  refine ⟨preserve_step s,fun V => by rw [sq]; exact step_comp s V V,?_⟩
  funext U
  simp [stepTurn,pivot,turn]

lemma subdivide (h : DensityOK H) (z : ActionOK A) (V : SU) (j : ℕ) :
    cost H (A (V^(2^j:ℕ))) ≤ (4:ℝ)^j * cost H (A V) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_mul,z.twice,pow_succ]
    have a := z.preserve (V^(2^j:ℕ))
    linarith only [chain h a a 1,ih]

lemma strict_angle (z : ActionOK A) (p : 0 < cost H (A V)) :
    0 < 1-halfTrace V := by
  have q := (le_abs_self _).trans (half_bounds V)
  by_contra! h
  have y := trace_rigid V (by linarith only [q,h])
  simp [y,z.unit,cost,shift] at p

end Fisher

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
