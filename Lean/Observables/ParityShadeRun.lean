import ParityShadeBlock
/-!
# Finite sums of chart coefficients on a physical lattice
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}


/-- A history with its exact alignment and its initial and successive
fields. The two independent natural parameters are the number of steps
from the separation to the terminal grid, and from the mesh to the separation. -/
structure Aligned (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (g : ℝ) (v : ℕ+) (P : Controls) (u w : ℕ) where
  h : CloverRun (separationIndex v l u) (meshIndex l w) hL P g
  length : h.n+1 = u+w
  endpt : (h.T (Fin.last h.n)).output = stop L g v
  exactPath : tracked S r hL h

variable {S r hL}

lemma fullFamily.aligned (f : fullFamily S r hL g v P) (q : 0 < u+w) :
    Nonempty (Aligned S r hL g v P u w) := by
  obtain ⟨h,n,t,e⟩ := f.2 u w q
  exact ⟨⟨h,n,t,e⟩⟩

namespace Aligned
variable (A : Aligned S r hL g v P u w) (hu : b ≤ u) (hw : b ≤ w)

def index (i : Fin (2*b)) := place A.length hu hw i

lemma relative (hg : 0 < g) (i : Fin (2*b)) :
    A.h.x (A.index hu hw i) = position l i :=
  place_scale S r hL hg A.h A.length A.endpt A.exactPath hu hw i

def coeff (c : A.h.Charts) (i : Fin (2*b)) :=
  let q := c (A.index hu hw i)
  (q.gaussianTerm + q.interactionTerm).im / distance L (fraction (separationIndex v l u))

theorem error (hl : 2 < l.val) (hg : 0 < g) (c : A.h.Charts) :
    |scaled (separationIndex v l u) (meshIndex l w) g hL - ∑ i, A.coeff hu hw c i| ≤
      highPrice P g (distance L (fraction (separationIndex v l u))) +
        outsideCost r*radius l b*(g/4) := by
  have t := scaled_band S r hL (radius_pos l b).le hg A.h A.exactPath c
  rw [localSum,window_eq S r hL hl hg A.h A.length A.endpt A.exactPath,
    middle_sum A.length hu hw,Finset.sum_div] at t
  exact t

#print axioms relative
#print axioms error
end Aligned
end YMCS.Torus.ParityClover.Grid
end
