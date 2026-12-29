import MassStopped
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

lemma compact_tilt {N : Shape} {Y X : Laws M} {W : Laws N} {b c K : ℝ}
    (u : W.positive) (v : W.good) (r : Run W X Y)
    (s : 1 ≤ F) (h : Centered Y F b c)
    (q : ∀ U : Field M, b * energy U + c ≤ K) :
    Y.mass / W.scale Y ≤ exp K := by
  have g := (r.pairs v).1
  have t (U) : W.normalized Y U ≤ W.mixture Y U * exp K := by
    apply Laws.comparison u g
    intro w
    have m := h U (Laws.alive g w)
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le s)] at m
    exact (le_abs_self _).trans ((le_mul_of_one_le_left (abs_nonneg _) s).trans
      (m.trans (q U)))
  have p := integral_mono (Y.ia.norm.div_const (W.scale Y))
    ((W.mixture_integrable Y).mul_const _) t
  rw [integral_div,integral_mul_const] at p
  have d := (Test.sure M).mean_rare ((Test.sure M).probability r v u)
  simp only [Test.sure,mul_one,neg_zero,Real.exp_zero] at d
  exact p.trans (mul_le_of_le_one_left (exp_pos _).le d)

lemma compact_lower {N : Shape} {Y X : Laws M} {W : Laws N} {K H : ℝ}
    (u : W.positive) (v : W.good) (g : Run W X Y)
    (r : Paid W Y H) (s : 1 ≤ F)
    (t : Periods p.C₃ p.r p.t p.s₂.r (1/8) M)
    (h : ∀ j, Forest.Fold.roomier M j → Centered Y F p.response
      (Forest.Fold.surcharge p.C₃ p.r (p.t/2) p.s₂.r M j))
    (q : ∀ U : Field M, p.response * energy U + 1/8 ≤ K) :
    -(log 2 + K) ≤ log (W.scale Y/‖W.trace‖) := by
  obtain ⟨j,a,_,e⟩ := t
  have w := Laws.scale_pos u Y
  have x := compact_tilt u v g s (h j a) (fun U =>
    le_trans (add_le_add le_rfl e) (q U))
  have b := (div_le_iff₀ w).mp x
  have d : ‖W.trace‖ ≤ 2 * (exp K * W.scale Y) := by linarith only [r.2.2.1,b]
  have m := log_le_log r.1 d
  rw [log_mul (by norm_num) (mul_pos (exp_pos _) w).ne',
    log_mul (exp_pos _).ne' w.ne',log_exp] at m
  rw [log_div w.ne' r.1.ne']
  linarith only [m]

lemma Schedule.row_steps {z : ℕ → Level} {u : Ledger z} {v : Level} {I J : Laws v.grid}
    {T : Profile v.grid}
    (plan : Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z 0).grid (z 0).coupling k n v I J T) :
    ∀ i < n, RowStep l (z i) (z (i+1)) := by
  induction plan with
  | start => intro i h; omega
  | next past a b c d e f ih =>
    intro i h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | w
    · exact adjacent (.next past.run a b c d e f)
    · exact ih i w

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
