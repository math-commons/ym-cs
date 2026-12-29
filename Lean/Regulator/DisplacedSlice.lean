import ColourIsometry
import CornerCovariance

open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice
open Prediction Cells Schur.Estimate LatticePaths
open scoped Classical
noncomputable section
variable (l : ℕ+) (M : Shape)


abbrev Modes := Free l M → Colour.Triple

def expand (g : Frames M) : Frames (fine l M) := g ∘ parent l M
def high (g : Frames M) (j : Free l M) :=
  Colour.adjoint (expand l M g j.val.1)

def displace (U : Field (fine l M)) (X : Modes l M) : Field (fine l M) :=
  fun e => if h : marked l M e then U e else Colour.move (X ⟨e,h⟩) * U e

lemma corners_expand (g : Frames M) : cornersOf l M (expand l M g) = g := by
  ext j
  simp only [cornersOf,expand,Function.comp_apply,parent_start]

lemma fixed_expand (g : Frames M) (e : Fixed l M) :
    expand l M g (Torus.step e.val.1 e.val.2) = expand l M g e.val.1 := by
  obtain ⟨e,x,rfl⟩ := e
  have a := congrArg (parent l M) (same_cell x)
  rw [parent_start,parent_start] at a
  change g (parent l M (prev x + d _ (last x))) = g (parent l M (prev x))
  rw [arrive,a]

variable {l M} {U : Field (fine l M)}
theorem raw_tree (h : OnTree l M U) (X : Modes l M) : OnTree l M (displace l M U X) := by
  refine tree_iff.mpr fun e => ?_
  rw [displace,dif_pos e.property,tree_iff.mp h e]

theorem rotate_tree (h : OnTree l M U) (g : Frames M) :
    OnTree l M (rotate (expand l M g) U) := by
  refine tree_iff.mpr fun e => ?_
  rw [rotate,fixed_expand l M g e,tree_iff.mp h e,mul_one,mul_inv_cancel]

theorem raw (g : Frames M) (X : Modes l M) :
    displace l M (rotate (expand l M g) U) (fun i => high l M g i (X i)) =
    rotate (expand l M g) (displace l M U X) := by
  funext e
  simp only [displace,rotate,high]
  split
  · rfl
  · rw [← mul_assoc,← mul_assoc,← Colour.intertwine]
    simp only [mul_assoc]

end
end YMCS.Torus.Vacuum.Slice
