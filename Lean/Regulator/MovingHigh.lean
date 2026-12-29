import MixedArguments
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

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

variable {s z : ℝ} (hs : 0 ≤ s) (rate : s ≤ r*(1/l.val))
  (root : Moment (anchor l M) (HighForm.root W.symm) r D)
  (hz : 0 ≤ z) (room : 3*D*z ≤ 1/2)


variable {Q : Lift l M}
  (f : Rows (marks l M) (rawMark l M) hr (1/2) (packed X T))
  (v : accepts hr δ Q) (tiny : δ ≤ 1/4)
  (g : Rows (fineMark (fine l M)) (fineMark (fine l M)) hr c U) (ce : c ≤ 1/4)

abbrev Changes (l : ℕ+) (M : Shape) := Letter l M → Series (Letter l M)

def trialRows (X : Displacement l M) (T : Fields M) (Y : Changes l M) (i : Letter l M) :=
  subst (packed X T i) ext + Y i

def rawRows (Q : Lift l M) (X : Displacement l M) (T : Fields M) (Y : Changes l M)
    (i : AngleSlot (fine l M)) := subst (Q i) (trialRows X T Y)

def updated (Q : Lift l M) (X : Displacement l M) (T : Fields M) (U : Fields (fine l M))
    (Y : Changes l M) (i : AngleSlot (fine l M)) :=
  (2:ℝ) • (rawRows Q X T Y i + subst (U i) (rawRows Q X T Y))

variable {Y : Changes l M} (y : Rows (expand ∘ marks l M) (mix l M) hs (1/2) Y)

include hr rate f y
lemma trial_price :
    Rows (expand ∘ marks l M) (mix l M) hs 1 (trialRows X T Y) := by
  intro i
  have e := move (mix l M) hs (rawMark l M) hr {marks l M i} expand
    (packed X T i) ext (expanding rate) (outer hs)
  rw [Set.image_singleton] at e
  exact (addCost _ _ _).trans ((add_le_add (e.trans (f i)) (y i)).trans (by norm_num))

include v
lemma raw_price :
    Rows (fineMark (fine l M)) (mix l M) hs δ (rawRows Q X T Y) := by
  intro i
  have j := trial_price hr hs rate f y
  have e := move (mix l M) hs (marks l M) hr {rescale l M (fineMark (fine l M) i)}
    expand (Q i) (trialRows X T Y) (expanding rate) j
  rw [Set.image_singleton] at e
  exact e.trans (reduce_rate (add_nonneg hr hr) hr (by linarith : r ≤ r+r) v i)

include tiny g ce
theorem updated_price :
    Rows (fineMark (fine l M)) (mix l M) hs 1 (updated Q X T U Y) := by
  have w := raw_price hr hs rate f v y
  have b := fun i => (w i).trans (by linarith : δ ≤ 1)
  have x : s ≤ r := rate.trans (mul_le_of_le_one_right hr ((div_le_one
    (by positivity : 0 < (l.val:ℝ))).mpr (by exact_mod_cast l.property)))
  intro i
  have e := move (mix l M) hs (fineMark (fine l M)) hr {fineMark (fine l M) i} id
    (U i) (rawRows Q X T Y) (fun _ _ => mul_le_mul_of_nonneg_right x dist_nonneg) b
  rw [Set.image_id] at e
  rw [updated,scaleCost,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left ((addCost _ _ _).trans (add_le_add (w i) (e.trans (g i))))
    (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith)

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
