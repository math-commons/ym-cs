import IntervalCarry
import DilationRules
open Filter Topology Finset
open scoped Classical
namespace YMCS.AnalyticHistory.Powers
noncomputable section
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {H M V : Shape} {s D L F : ℝ} (h : 0 < s)
    {l : ℕ+} {b : ℕ} (B : Site V → Site H)

variable (P : Map (fine l H) H) (Q : Map H V)

abbrev Face (H : Shape) := Letter H × Axis

def links (P : Map H V) (a : Axis) : Links H (Series (Letter V)) :=
  fun y i => P.rows ((y,i),a)

def feet (f : Face H) := tail f.1

def faces (P : Map H V) (f : Face H) :=
  curl (links P (color f.1)) (feet f) (axis f.1) f.2

def basic (H : Shape) : Map H H := Arrow.same _ _

/-- Entries of the two real row matrices.  The second one extends
the transported curl to arbitrary coarse faces. -/
structure Single (l : ℕ+) (s D : ℝ) (P : Map (fine l H) H) : Prop where
  parent : P.dest = Cells.parent l H
  link : ∀ i, ∃ a : Letter H → ℝ, P.rows i = ∑ j, a j • variableRow j ∧
    carries s l (tail i) tail a ≤ D*Path.ratio l
  curl : ∀ i, ∃ a : Face H → ℝ, faces P i = ∑ j, a j • faces (basic H) j ∧
    carries s l (feet i) feet a ≤ D*Path.ratio l*Path.ratio l

lemma pull_sum {ι : Type} [Fintype ι] (a : ι → ℝ) (Y : ι → Series (Letter H)) :
    subst (∑ i, a i • Y i) Q.rows = ∑ i, a i • subst (Y i) Q.rows := by
  change applyRows Q.rows Q.bound (∑ i, a i • Y i) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => ClassicalTail.subst_smul _ _ _ Q.bound

lemma pull_faces (R : Map M H) (i : Face M) :
    subst (faces R i) Q.rows = faces (R.join Q) i := by
  change applyRows Q.rows Q.bound (faces R i) = _
  rw [faces,Path.curl,map_sub,map_sub,map_add]
  rfl

lemma basic_faces (i : Face H) : subst (faces (basic H) i) Q.rows = faces Q i := by
  rw [pull_faces]
  simp only [faces,Path.curl,links,basic,Arrow.same,Arrow.join,readsRow]
end
end YMCS.AnalyticHistory.Powers
