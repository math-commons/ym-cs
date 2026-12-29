import CellEight
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {s a b : ℕ} {f : Probe}


open YMCS.StripPrice.Cut

open Vacuum.Forest
variable {N D H : Shape}

/-- The single-cell form of (D) with the eight reflected copies kept.
The test is measurable, [0,1]-valued, and uses only links with both
endpoints in the cell. It need not be invariant under gauge rotations.
The two origins and all three integer remainders are arbitrary. -/
theorem reflected_single_cell (p : 0 ≤ β) (K : ℤ) (w : Tall (2*(r+1)) N)
    (v : Full (r+1) D) (t : Half (r+1) H)
    (x : Site N) (y : Site D) (z : ∀ d, block r d f) :
    let W := Laws.start N β K
    let A := Laws.start D β K
    let J := Laws.start H β K
    let u := located x f
    let g := located y (reflected r f)
    Spread J.zE A.zE (u.pure W / W.zE) (g.pure A / A.zE) ∧
    Spread J.zP A.zP (u.doubled W / W.zP) (g.doubled A / A.zP) := by
  have d (k : ℤ) := (eight_matrices p k w v t x y z).spread p
  have e := d 0
  have replace (M : Shape) := (empty_law β K (Test.sure M)).2
  rw [replace H,replace D,replace N,(empty_law _ K (located x f)).1,
    (empty_law _ K (located y (reflected r f))).1] at e
  exact ⟨e,d K⟩

end Chart

end Bridge

end
end YMCS.Torus
