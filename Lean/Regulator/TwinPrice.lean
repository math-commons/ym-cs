import TwinRoot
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

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

lemma two_units {x y : ℂ} {D E : ℝ}
    (b : 0 < D) (q : E = 2*D) (h : ‖x / (D:ℂ) - y / (E:ℂ)‖ ≤ a) :
    ‖y/2 - x‖ ≤ D*a := by
  have e : y/2 - x = -((D:ℂ)*(x/D-y/E)) := by
    rw [q]
    push_cast
    have v : (D:ℂ) ≠ 0 := by exact_mod_cast b.ne'
    field_simp
    ring
  rw [e,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos b]
  exact mul_le_mul_of_nonneg_left h b.le

lemma close_exp {x y : ℂ} (h : ‖y-x‖ ≤ a) (b : a ≤ 1) :
    ‖Complex.exp y - Complex.exp x‖ ≤ (2*a)*‖Complex.exp x‖ := by
  have e : Complex.exp y - Complex.exp x =
      (Complex.exp (y-x)-1)*Complex.exp x := by
    rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel]
  rw [e,norm_mul]
  exact mul_le_mul_of_nonneg_right ((Complex.norm_exp_sub_one_le (h.trans b)).trans
    (by linarith)) (norm_nonneg _)

lemma roots_agree {x y z : ℂ} (e : x^2 = y^2)
    (u : ‖x-z‖ ≤ (1/2)*‖z‖) (v : ‖y-z‖ ≤ (1/2)*‖z‖) :
    x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with p|p
  · exact p
  subst x
  have w := norm_add_le (-y-z) (y-z)
  rw [show -y-z+(y-z) = -(z+z) by ring,norm_neg,← two_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at w
  have j : z = 0 := norm_le_zero_iff.mp (by linarith)
  rw [j,sub_zero,norm_zero] at v
  have := norm_le_zero_iff.mp (show ‖y‖ ≤ 0 by linarith)
  simp [this]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
