import LeadingOrder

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

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

variable (ht : 0 < τ)

def coarseAxis (l : ℕ+) (M : Shape) : Letter l M → OutputSeries M :=
  Sum.elim 0 (half M)

def freeAxis (l : ℕ+) (M : Shape) : Letter l M → Series (Slot l M) :=
  Sum.elim (fun i => letter i 1) 0

def along {I : Type} (U : Joint l M) (T : Letter l M → Series I) (y : Site M) :=
  subst (U y) T

def piece {I : Type} (U : Joint l M) (T : Letter l M → Series I) (y : Site M) :=
  degreePart 2 (along U T y)

include hr
lemma coarse_axis :
    Rows (marks l M) (rawMark l M) hr 1 (coarseAxis l M) := by
  rintro (i|i)
  · simp [coarseAxis,zeroCost]
  exact (half_bound hr l M i).trans (by norm_num)

lemma free_axis :
    Rows (marks l M) loc hr 1 (freeAxis l M) := by
  rintro (i|i)
  · change cost (w loc hr {loc i}) (letter i 1) ≤ 1
    rw [letter,atomCost]
    simp [w,Finsupp.support_single]
  simp [freeAxis,zeroCost]

theorem piece_price {I : Type} {T : Letter l M → Series I} (q : I → Scaled l M)
    (f : Rows (marks l M) q hr 1 T) (g : jointPays (add_nonneg hr hr) R U) (y : Site M) :
    cost (w q hr {Slice.corner l M y}) (piece U T y) ≤ R := by
  have k := move q hr (marks l M) (add_nonneg hr hr) {Slice.corner l M y} id (U y) T
    (fun _ _ => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) dist_nonneg) f
  rw [Set.image_id] at k
  exact (select_bound _ (· = 2) _).trans (k.trans (g y))

theorem coarse_price (g : jointPays (add_nonneg hr hr) R U) :
    pays hr R (piece U (coarseAxis l M)) := by
  intro y
  rw [same_cost hr l]
  exact piece_price hr U _ (coarse_axis hr) g y

omit hr in
lemma coarse_read (hu : Box u) :
    SeriesGradient.total (along U (coarseAxis l M)) u =
    SeriesGradient.total U (argument u 0) := by
  refine sum_congr rfl fun i _ => apply_rows
    (row_norm _ _ _ _ (coarse_axis (l := l) (M := M) (le_refl (0:ℝ))))
    hu (box_arg u 0 hu (by intro j; simp)) ?_ _
  rintro (j|j)
  · simp [coarseAxis,argument]
  exact half_reads u hu j

omit hr in
lemma free_read (hx : Box x) :
    SeriesGradient.total (along U (freeAxis l M)) x =
    SeriesGradient.total U (argument 0 x) := by
  refine sum_congr rfl fun i _ => apply_rows
    (row_norm _ _ _ _ (free_axis (l := l) (M := M) (le_refl (0:ℝ))))
    hx (box_arg 0 x (by intro j; simp) hx) ?_ _
  rintro (j|j)
  · change evaluate _ (letter j 1) = (x j : ℂ)
    rw [letter_eval,mul_one]
  simp [freeAxis,argument]

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
