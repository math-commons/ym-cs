import RectRates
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

lemma shrink {C h : ℝ} (x : 0 ≤ r) (pay : C ≤ exp r) (gap : 16*r ≤ h) :
    C*exp (-h) ≤ exp (-(12*r)) := by
  apply (mul_le_mul_of_nonneg_right pay (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

lemma shrink_sum (p : 4 ≤ r) {y z : ℝ}
    (h : y ≤ exp (-(12*r))) (k : z ≤ exp (-(12*r))) :
    y/2+z ≤ exp (-(8*r)) := by
  have l : 2 ≤ exp (4*r) := by linarith [add_one_le_exp (4*r)]
  have g := mul_le_mul_of_nonneg_right l (exp_pos (-(12*r))).le
  rw [← exp_add,show 4*r + -(12*r) = -(8*r) by ring] at g
  linarith [exp_pos (-(12*r))]

lemma thermal_scale (h : β*t^2 = (l.val:ℝ)) (p : 0 < t) (δ : ℝ) :
    (δ/t)^2 = δ^2*(β/l.val) := by
  rw [div_pow,← h]
  have v : β ≠ 0 := left_ne_zero_of_mul (h.trans_ne (by positivity))
  field_simp

lemma fits {R : ℝ} (s : Rect M N) (y : 16 ≤ l.val)
    (cap : R^2 ≤ exp r) (large : 4 ≤ r)
    (cost₁ : 32*Comparison.multiplicity l*R^2 ≤ exp r)
    (cost₂ : 6*Comparison.multiplicity l ≤ exp r)
    (cost₃ : Comparison.multiplicity l*K*highShell l (γ/2) ≤ exp r)
    (cost₄ : (l.val:ℝ)^3 ≤ exp r)
    (shell : 16*r ≤ η*m/2) (tail : 16*r ≤ γ*m/2) :
    Fits l s m η γ K R r (count (fine l N)*exp (-(r*l.val))) := by
  have x : 0 ≤ r := by linarith
  have w := Forest.count_pos N
  refine ⟨⟨cap.trans (exp_le_exp.mpr (by linarith)),?_,?_,large,w⟩,?_⟩
  · rw [Comparison.count]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      ((shrink x cost₁ shell).trans (exp_le_exp.mpr
      (show -(12*r) ≤ -(8*r) by linarith))) w.le)
    unfold Forest.count
    ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left cost₂ w.le)
    have h : (Fintype.card (Free l N):ℝ) = Comparison.multiplicity l * count N :=
      Comparison.count l N
    rw [s.size_modes,Nat.cast_mul] at h ⊢
    linarith only [h]
  · have g : (16:ℝ) ≤ l.val := by exact_mod_cast y
    have u := shrink_sum large (shrink x cost₃ tail) (shrink x cost₄
      (show 16*r ≤ r*l.val by linarith [mul_le_mul_of_nonneg_left g x]))
    rw [Forest.count_dilation,Comparison.count]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left u w.le)
    unfold Forest.count
    ring

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
