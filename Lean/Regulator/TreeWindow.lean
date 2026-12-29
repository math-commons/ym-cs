import CommonCuts
import DisplacedSlice
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

/-- A physical test is applied to the tree representative and the
actual output. Its values away from the tree need no invariance. -/
structure Window (l : ℕ+) (M : Shape) where
  region : Set (Field (fine l M) × Field M)
  borel : MeasurableSet region
  frames : ∀ (g : Frames M) U V, OnTree l M U →
    ((rotate (expand l M g) U,rotate g V) ∈ region ↔ (U,V) ∈ region)

namespace Window

lemma fixes {U : Field (fine l M)} (h : OnTree l M U) : project l M U = U := by
  funext e
  simp [project,rotate,h _]

theorem covariance (g : Frames (fine l M)) (U : Field (fine l M)) :
    project l M (rotate g U) =
    rotate (expand l M (cornersOf l M g)) (project l M U) := by
  have a (x : Site (fine l M)) :
      frame l M (rotate g U) x =
      expand l M (cornersOf l M g) x * frame l M U x * (g x)⁻¹ := by
    rw [frame,rotated_word,
      show (links U).endAt (Cells.start l (parent l M x)) (tree l M x) = x
        from Cells.endpoint x]
    rfl
  funext e
  simp only [project,rotate,a]
  group

variable (D : Window l M)

def cut : Cut l M where
  accept U V := D.region.indicator (fun _ => (1:ℝ)) (project l M U,V)
  meas := (measurable_const.indicator D.borel).comp
    (((cont_project l M).measurable.comp measurable_fst).prodMk measurable_snd)
  lo U V := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  hi U V := by simp only [Set.indicator]; split <;> norm_num

theorem rotate_K (g : Frames M) (U : Field (fine l M)) (V : Field M) :
    D.cut.K s (rotate (expand l M g) U) (rotate g V) = D.cut.K s U V := by
  have e := kernel_covariant s (expand l M g) U V
  rw [corners_expand] at e
  simp only [Cut.K,cut,Set.indicator,e,covariance,corners_expand,
    D.frames _ _ _ (on_project _ _ _)]

def fiber (V : Field M) : Set (Moving l M) :=
  {z | (restore l M z,V) ∈ D.region}

lemma measurable_fiber (V : Field M) : MeasurableSet (D.fiber V) :=
  ((measurable_restore l M).prodMk measurable_const) D.borel

end Window

end
end YMCS.Torus.Vacuum.Comparison
