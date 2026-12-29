import RectLayer
import MassWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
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

lemma polynomial (p : 0 < σ) (C : ℝ) (j : ℕ) :
    ∀ᶠ x : ℝ in atTop, C*x^j ≤ exp (σ*x) := by
  have g := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero j σ p).const_mul C
  rw [mul_zero] at g
  filter_upwards [g.eventually (gt_mem_nhds zero_lt_one)] with x h
  change C*(x^(j:ℝ)*exp (-σ*x)) < 1 at h
  rw [rpow_natCast,neg_mul,exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_one (exp_pos _)] at h
  exact h.le

/-- Only a lower bound on the physical period in each direction. -/
def SideFloor (a F : ℝ) (M : Shape) := ∀ i, a*F ≤ ((M i).val:ℝ)

lemma smallest (q : SideFloor a F M) :
    ∃ m : ℕ, Tall m M ∧ a*F ≤ (m:ℝ) := by
  obtain ⟨i,_,h⟩ := exists_min_image univ (fun j => (M j).val) univ_nonempty
  exact ⟨_,fun k => h k (mem_univ k),q i⟩

lemma refine_box (q : SideFloor a F M) (l : ℕ+) :
    SideFloor a (F*l.val) (fine l M) := by
  intro i
  change a*(F*l.val) ≤ (↑(l.val * (M i).val) : ℝ)
  rw [Nat.cast_mul,mul_comm F,← mul_assoc,mul_comm a,mul_assoc]
  exact mul_le_mul_of_nonneg_left (q i) (by positivity)

lemma higher (B : ℝ) (p : 0 < σ) : ∀ᶠ x : ℝ in atTop, B ≤ σ*x := by
  filter_upwards [eventually_ge_atTop (B/σ)] with x h
  rw [mul_comm]
  exact (div_le_iff₀ p).mp h

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
