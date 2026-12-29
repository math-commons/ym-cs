import RawComparison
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

variable {Y Z : AngleSlot (fine l M) → OutputSeries M}

def canonical (Y : AngleSlot (fine l M) → OutputSeries M) (U : Fields (fine l M))
    (i : AngleSlot (fine l M)) :=
  (2:ℝ) • (Y i + subst (U i) Y)

def reference (L : Lift l M) (i : AngleSlot (fine l M)) := (2:ℝ) • base L i

theorem undo_cost (hl : 2 ≤ l.val) (a : close hr δ Y) (b : δ ≤ 1)
    (f : Rows (fineMark (fine l M)) (fineMark (fine l M)) hr c U) :
    close hr c (fun i => subst (U i) Y) := by
  intro i
  have sh (x y : Point (fine l M) 1) :
      r * dist (rescale l M x) (rescale l M y) ≤ r * dist x y :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : r ≤ r+r) dist_nonneg) (short hr hl x y)
  have m := move (rawMark l M) hr (fineMark (fine l M)) hr {fineMark (fine l M) i}
    (rescale l M) (U i) Y sh (fun k => (a k).trans b)
  rw [Set.image_singleton] at m
  exact m.trans (f i)

theorem wrap (hl : 2 ≤ l.val) (a : close hr δ Y) (b : δ ≤ 1/4)
    (g : close hr (δ/2) (base L)) (q : close hr d (Y - base L))
    (f : Rows (fineMark (fine l M)) (fineMark (fine l M)) hr c U) (e : c ≤ 1/4) :
    close hr δ (reference L) ∧ close hr 1 (canonical Y U) ∧
      close hr (2*(d+c)) (reference L - canonical Y U) := by
  have k := undo_cost hr hl a (by linarith) f
  have p : |(2:ℝ)| = 2 := by norm_num
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [reference,scaleCost,p]
    linarith [g i]
  · intro i
    rw [canonical,scaleCost,p]
    exact (mul_le_mul_of_nonneg_left ((addCost _ _ _).trans (add_le_add (a i) (k i)))
      (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith)
  intro i
  rw [Pi.sub_apply,← neg_sub,← neg_one_smul ℝ,scaleCost,abs_neg,abs_one,one_mul,
    canonical,reference,← smul_sub,scaleCost,p,add_comm,add_sub_assoc,add_comm]
  exact mul_le_mul_of_nonneg_left ((addCost _ _ _).trans (add_le_add (q i) (k i))) (by norm_num)

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
