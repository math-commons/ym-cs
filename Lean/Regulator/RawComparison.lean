import PairedArguments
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

variable (cap : Reference P L D h R D₀ δ)
    (pos : 0 < ρ) (small : ρ ≤ 1) (thin : R*ρ ≤ δ/2)
    (a : Rows (fineMark M) (fineMark M) h.le c T) (e : c ≤ 1)
    (v : Rows loc (rawMark l M) h.le d X) (u : d ≤ 1) (z : 0 ≤ c) (y : 0 ≤ d)

def base (L : Lift l M) (i : AngleSlot (fine l M)) := subst (L i) (straight l M)

def pass (Q : Lift l M) (X : Displacement l M) (T : Fields M)
    (i : AngleSlot (fine l M)) := subst (Q i) (packed X T)

def close (hr : 0 ≤ r) (b : ℝ) (S : AngleSlot (fine l M) → OutputSeries M) :=
  Rows (rescale l M ∘ fineMark (fine l M)) (rawMark l M) hr b S

include cap pos small thin a e v u z y
theorem raw :
    close h.le (δ/2) (base L) ∧
    close h.le δ (pass (adjusted P L ρ).angled X T) ∧
    close h.le (ρ*R+(d+c)) (pass (adjusted P L ρ).angled X T - base L) := by
  obtain ⟨b,t,w⟩ := pair h.le a e v u z y
  have f := reduce_rate (add_nonneg h.le h.le) h.le (by linarith : r ≤ r+r) cap.linear
  have g := reduce_rate (add_nonneg h.le h.le) h.le (by linarith : r ≤ r+r) cap.angles
  have m := fun i => AnalyticHistory.residual_bound pos small _ _ (g i)
  have o := fun j => (row_norm _ _ _ _ t j).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have j (i) : pass (adjusted P L ρ).angled X T i =
      subst (L i) (packed X T) +
      subst (AnalyticHistory.residual ρ (P.angled i)) (packed X T) :=
    map_add (action _ o) _ _
  refine ⟨fun i => (move_cost _ _ _ _ _ b).trans (f i),?_,?_⟩
  · intro i
    rw [j]
    exact (addCost _ _ _).trans ((add_le_add ((move_cost _ _ _ _ _ t).trans (f i))
      ((move_cost _ _ _ _ _ t).trans (m i))).trans (by linarith))
  intro i
  rw [Pi.sub_apply,j,base,add_comm,add_sub_assoc]
  refine (addCost _ _ _).trans (add_le_add ((move_cost _ _ _ _ _ t).trans (m i)) ?_)
  refine (difference _ _ _ _ _ t b (add_nonneg y z) w).trans ?_
  have n := (f i).trans (by linarith [cap.bound.2.1] : δ/2 ≤ 1/2)
  nlinarith

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
