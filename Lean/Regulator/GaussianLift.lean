import ZeroLift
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

variable (u : InputValue M)

def GaussianLift (r : ℝ) (Q : Lift l M) (X : Displacement l M)
    (T : Fields M) (U : Fields (fine l M)) (S : AnalyticHistory.Map (fine l M) M) :=
  ∀ {F : Space2 l M → ℝ} (W : Form F) {D : ℝ},
    Moment (anchor l M) (HighForm.root W.symm) r D →
    ∀ {m H : ℝ} (a : Scale l m H), a.r ≤ r*(1/l.val) →
    ∀ z : ℝ, 0 ≤ z → 3*D*z ≤ 1/2 →
      TwoFields.accepts a (TwoFields.corners l M) (raised W z Q X T U) ∧
      ∀ u : InputValue M, TwoFields.agreesAtZero (raised W z Q X T U)
        (coord u) (fun _ => u.le _) S u

def Flexible (r : ℝ) (Q : Lift l M) (X : Displacement l M)
    (T : Fields M) (U : Fields (fine l M)) (S : AnalyticHistory.Map (fine l M) M) :=
  ∀ {m H : ℝ} (a : Scale l m H), a.r ≤ r*(1/l.val) →
    ∀ Y : Changes l M,
    Rows (expand ∘ marks l M) (mix l M) a.disk.data.pos.le (1/2) Y →
    (∀ (u : InputValue M) i, evaluate (atZero u l) (Y i) = 0) →
    TwoFields.accepts a (TwoFields.corners l M) (updated Q X T U Y) ∧
    ∀ u : InputValue M, TwoFields.agreesAtZero (updated Q X T U Y)
      (coord u) (fun _ => u.le _) S u

include hr f v tiny g ce
theorem flexible (S : AnalyticHistory.Map (fine l M) M) (e : S.rows = canonical (pass Q X T) U) :
    Flexible r Q X T U S := by
  intro m H a rate Y y zero
  have p := a.disk.data.pos.le
  refine ⟨updated_price hr p rate f v tiny g ce y,?_⟩
  intro u i
  rw [e]
  exact updated_zero hr p rate f v tiny u y (zero u) i

theorem gaussian (S : AnalyticHistory.Map (fine l M) M) (e : S.rows = canonical (pass Q X T) U) :
    GaussianLift r Q X T U S := by
  intro F W D root m H a rate z hz room
  have p := a.disk.data.pos.le
  refine ⟨raised_bound W hr p rate root hz room f v tiny g ce,?_⟩
  intro u i
  rw [e]
  exact raised_zero W hr p rate root hz room f v tiny u i

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
