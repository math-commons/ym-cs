import StripCutWordBandEventL2WilsonDispSegment
import StripCutWordBandEventL2WilsonDispAlignment
/-! The relative transport of the two staples has the trace of an ordinary unsmeared rectangle, one lattice spacing across and of length the sum of the offsets. -/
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

def thin (X : Links N) (x : Plane.Base N) (a : Fin 2) (n : ℕ) :=
  (X (x,a) * walk X (across a) (Plane.δ a x) n) *
    (walk X (across a) x n * X (advance (across a) n x,a))⁻¹

lemma thin_loop (X : Links N) (x : Plane.Base N) (a : Fin 2) (n : ℕ) :
    halfTrace (thin X x a n) =
      if a = 0 then halfTrace (loop X x 1 n) else halfTrace (loop X x n 1) := by
  fin_cases a
  · simp [thin,loop,Rectangle.across,walk_one,advance_one]
  · change halfTrace (thin X x 1 n) = halfTrace (loop X x n 1)
    rw [← trace_inv (thin X x 1 n)]
    simp [thin,loop,Rectangle.across,walk_one,advance_one]

lemma join_detours (X : Links N) (x : Plane.Base N) (a : Fin 2) (i j : ℕ) :
    let y := start x (across a) j
    let L := walk X (across a) y j
    detour X x a j false * (detour X x a i true)⁻¹ =
      L⁻¹ * thin X y a (j+i) * L := by
  dsimp only [thin]
  rw [side_start,join_start,join_start,join_shift,advance_start]
  simp only [detour,leg,offsite,Bool.false_eq_true,if_false,if_true]
  group

lemma relative_trace (X : Links N) (x : Plane.Base N) (a : Fin 2) (i j : ℕ) :
    halfTrace ((detour X x a i true)⁻¹ * detour X x a j false) =
      halfTrace (thin X (start x (across a) j) a (j+i)) := by
  have h (A B : SU) : halfTrace (A*B) = halfTrace (B*A) := by
    rw [halfTrace,halfTrace,su_cyclic]
  rw [h,join_detours]
  simpa only [inv_inv] using half_conj (walk X (across a) (start x (across a) j) j)⁻¹
    (thin X (start x (across a) j) a (j+i))

theorem deficit_thin (r : ℕ) (e : Plane.Edge N) (i j : Fin (r+1)) (X : Links N) :
    deficit r e (i,true) (j,false) X =
      1 - halfTrace (thin X (start e.1 (across e.2) j.val) e.2 (j.val+i.val)) := by
  exact congrArg (fun t => 1-t) (relative_trace X e.1 e.2 i.val j.val)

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
