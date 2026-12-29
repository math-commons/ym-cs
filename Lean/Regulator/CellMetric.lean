import NewTail

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)


def fineMark (N : Shape) (i : AngleSlot N) := locate i.1.1

def pin (l : ℕ+) (M : Shape) (x : Point M 1) : Scaled l M :=
  Slice.corner l M x.get

lemma iso (l : ℕ+) (M : Shape) : Isometry (pin l M) := by
  have e (s : ℝ) (t : s = ratio l) :
      Isometry (fun x : Point M 1 => resize s (locate (Cells.start l x.get))) := by
    subst s; exact isometry l M
  exact e (1/l.val) (one_div _)

lemma pin_bound (x : Site (fine l M)) :
    dist (Slice.corner l M (parent l M x)) (scaledSite l x) ≤ 3 := by
  have e (s : ℝ) (t : s = ratio l) :
      dist (resize s (locate (Cells.start l (parent l M x)))) (resize s (locate x)) ≤ 3 := by
    subst s; exact distance_corner l x
  exact e (1/l.val) (one_div _)

lemma same_cost (l : ℕ+) (y : Site M) (F : OutputSeries M) :
    cost (w (fineMark M) hr {locate y}) F =
      cost (w (rawMark l M) hr {Slice.corner l M y}) F := by
  rw [cost,cost]
  apply tsum_congr
  intro m
  have e := (iso l M).diam_image ({locate y} ∪ fineMark M '' (m.support : Set (AngleSlot M)))
  rw [Set.image_union,Set.image_singleton,Set.image_image] at e
  exact congrArg (fun u => Real.exp (r*u) * ‖entry m F‖) e.symm

def rescale (l : ℕ+) (M : Shape) (x : Point (fine l M) 1) : Scaled l M :=
  resize (1/l.val) x

include hr in
lemma short (hl : 2 ≤ l.val) (x y : Point (fine l M) 1) :
    (r+r) * dist (rescale l M x) (rescale l M y) ≤ r * dist x y := by
  have z : (2:ℝ) ≤ l.val := by exact_mod_cast hl
  rw [rescale,rescale,YMCS.Ward.Path.scaled (by positivity),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  rw [one_div,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  nlinarith

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
