import RectRates
import DeckLive
import AngleReserve
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover
variable {N : Shape} {δ t b c μ η γ ξ B K r σ β : ℝ} {s : Rect M N} {m : ℕ}

variable {X : Laws M} {Y : Laws N} {A : Field M → ℝ}

lemma alive (w : FoldBudget l k t c η γ D K μ) (pc : 0 < c) (cb : c < b)
    (z : CutPath l τ t c b δ η γ D k n β A X) :
    ∀ j, component X j 1 ≠ 0 := by
  have u := z.laws.2
  have j : X.a 1 ≠ 0 := by
    cases z with
    | start M β =>
      change density β k (1:Field M) ≠ 0
      rw [density]
      apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')
      have g := small_entry (M := M) w (u := 0) (by simpa using pc.le)
      rw [Continuation.exp_zero] at g
      apply norm_ne_zero_iff.mp
      rw [Forest.WilsonBall.det_norm]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (nonsingular g))
    | next B E W prev he rad step hs d =>
      have y := (d.live .signed).2 0 (by simpa using pc.trans cb)
      rw [Continuation.exp_zero] at y
      exact y
  have r := Laws.alive u j
  intro i
  cases i
  · exact j
  · exact Complex.ofReal_ne_zero.mpr r.2.1.ne'
  · exact Complex.ofReal_ne_zero.mpr r.2.2.ne'

lemma GoodLaw.price (pc : 0 < c) (z : GoodLaw s t c K X Y)
    (live : ∀ j, component Y j 1 ≠ 0) (j : LawIndex) :
    |s.degree*log ‖component X j 1‖ - log ‖component Y j 1‖| ≤ K := by
  obtain ⟨ξ,q,d⟩ := z j
  have y := d.atAngle 0 (by simpa using pc.le)
  rw [Continuation.exp_zero,show s.copy 1 = 1 by rfl] at y
  exact y.at_degree q (live j)


lemma GoodLaw.loss (pc : 0 < c) (z : GoodLaw s t c K X Y)
    (live : ∀ j, component Y j 1 ≠ 0) :
    |s.degree*X.loss 1 - Y.loss 1| ≤ 2*K := by
  have f := z.price pc live .signed
  have g := z.price pc live .empty
  have h := z.price pc live .paired
  change |s.degree*log ‖X.a 1‖ - log ‖Y.a 1‖| ≤ K at f
  change |s.degree*log ‖(X.e 1:ℂ)‖ - log ‖(Y.e 1:ℂ)‖| ≤ K at g
  change |s.degree*log ‖(X.p 1:ℂ)‖ - log ‖(Y.p 1:ℂ)‖| ≤ K at h
  simp only [Complex.norm_real,Real.norm_eq_abs,Real.log_abs] at g h
  unfold Laws.loss
  rw [abs_le] at f g h ⊢
  constructor <;> linarith

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
