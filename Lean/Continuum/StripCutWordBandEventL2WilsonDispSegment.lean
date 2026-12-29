import StripCutWordBandEventL2WilsonDispBank
/-! Concatenate adjacent straight pieces of a lattice path. A straight segment crossing the original edge can be factored at that edge. -/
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
open Rectangle
variable {x : Plane.Base N} {e : Plane.Edge N}

lemma join_shift (a : Fin 2) (x : Plane.Base N) (m n : ℕ) :
    advance a (m+n) x = advance a n (advance a m x) := by
  rw [add_comm m n]
  exact Function.iterate_add_apply _ _ _ _

lemma join_walk (X : Links N) (a : Fin 2) (x : Plane.Base N) (m n : ℕ) :
    walk X a x (m+n) = walk X a x m * walk X a (advance a m x) n := by
  induction n with
  | zero => simp [walk]
  | succ n h =>
    rw [← Nat.add_assoc,walk,h,join_shift,walk,mul_assoc]

lemma join_start (X : Links N) (a : Fin 2) (x : Plane.Base N) (m n : ℕ) :
    walk X a (start x a m) (m+n) = walk X a (start x a m) m * walk X a x n := by
  rw [join_walk,advance_start]

lemma side_start (x : Plane.Base N) (a : Fin 2) (m : ℕ) :
    Plane.δ a (start x (across a) m) = start (Plane.δ a x) (across a) m :=
  offsite_comm x a m false

lemma advance_one (a : Fin 2) (x : Plane.Base N) : advance a 1 x = Plane.δ a x := rfl

lemma walk_one (X : Links N) (a : Fin 2) (x : Plane.Base N) :
    walk X a x 1 = X (x,a) := by simp [walk,Rectangle.advance]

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
