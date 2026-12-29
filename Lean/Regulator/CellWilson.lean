import CellFinite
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

/-- Scalar single-cell transfer for the genuine exponential Wilson
weight. No matrix approximation remains in the statement. -/
theorem single_cell (p : 0 ≤ β) (K : ℤ) (w : Tall (2*a) N)
    (v : Full a D) (t : Half a H) {x : Site N} {y : Site D}
    {u : Test N} {g : Test D} {m : ℕ} (h : 2*(m+2) ≤ a) (z : Twin x y m u g) :
    let W := Laws.start N β K
    let A := Laws.start D β K
    let J := Laws.start H β K
    Spread J.zE A.zE (u.pure W / W.zE) (g.pure A / A.zE) ∧
    Spread J.zP A.zP (u.doubled W / W.zP) (g.doubled A / A.zP) := by
  have d (k : ℤ) := (finite_wilson p k a N D H w v t h z).spread p
  have e := d 0
  have replace (M : Shape) := (empty_law β K (Test.sure M)).2
  rw [replace H,replace D,replace N,(empty_law _ K u).1,(empty_law _ K g).1] at e
  exact ⟨e,d K⟩

end Chart

end Bridge

end
end YMCS.Torus
