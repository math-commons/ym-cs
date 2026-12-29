import MovingHigh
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

def turn (Q : Lift l M) (X : Displacement l M) (T : Fields M)
    (i : AngleSlot (fine l M)) := subst (Q i) (joined W z X T)

def raised (z : ℝ) (Q : Lift l M) (X : Displacement l M) (T : Fields M) (U : Fields (fine l M))
    (i : AngleSlot (fine l M)) :=
  (2:ℝ) • (turn (z := z) W Q X T i + subst (U i) (turn (z := z) W Q X T))

include hr root rate hz room f v
lemma turn_bound :
    Rows (fineMark (fine l M)) (mix l M) hs δ (turn (z := z) W Q X T) :=
  raw_price hr hs rate f v (noise_bound W hs rate root hz room)

include tiny g ce
theorem raised_bound :
    Rows (fineMark (fine l M)) (mix l M) hs 1 (raised W z Q X T U) :=
  updated_price hr hs rate f v tiny g ce (noise_bound W hs rate root hz room)

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
