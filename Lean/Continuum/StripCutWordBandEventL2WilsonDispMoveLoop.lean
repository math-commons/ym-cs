import StripCutWordBandEventL2WilsonDispMovePlane
/-! All based holonomies of ordinary spatial rectangles commute with translation of the field. -/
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
namespace Spatial
open Rigid Rectangle
variable {β : ℝ} {A B : ℕ}

lemma advance_add (x z : Plane.Base N) (a : Fin 2) (n : ℕ) :
    advance a n x + z = advance a n (x+z) := by
  fin_cases a <;> apply Prod.ext <;> simp [advance_x,advance_y,add_right_comm]

lemma walk_shift (X : Links N) (z : Plane.Base N) (x : Plane.Base N) (a : Fin 2) (n : ℕ) :
    walk (shift z X) a x n = walk X a (x+z) n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [walk,walk,h]
    simp only [shift,advance_add]

lemma loop_shift (X : Links N) (z x : Plane.Base N) (m n : ℕ) :
    loop (shift z X) x m n = loop X (x+z) m n := by
  simp only [loop,walk_shift,advance_add]

lemma strip_shift (X : Links N) (z x : Plane.Base N) (o : Fin 2) (d : ℕ) :
    stripLoop x o d (shift z X) = stripLoop (x+z) o d X := by
  simp only [stripLoop,loop_shift]

end Spatial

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
