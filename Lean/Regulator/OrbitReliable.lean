import OrbitLaw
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

lemma double_small (v : 5 ≤ x) : 2*exp (-(8*x)) ≤ exp (-(4*x)) := by
  have u : 2 ≤ exp (4*x) := by linarith only [add_one_le_exp (4*x),v]
  apply (mul_le_mul_of_nonneg_right u (exp_pos (-(8*x))).le).trans
  rw [← exp_add,show 4*x + -(8*x) = -(4*x) by ring]

lemma reliable_perturb (I J W : Laws M) (p : 0 < ‖I.trace‖) (v : 5 ≤ x)
    (d : (I.sub (J.inner a)).mass / ‖I.trace‖ ≤ 2*exp (-(8*x)))
    (b : J.mass / ‖I.trace‖ ≤ exp x)
    (e : (W.sub (J.inner a)).mass ≤ exp (-(8*x)) * J.mass) :
    I.Reliable W x := by
  have z := (div_le_div_of_nonneg_right ((J.inner_mass a)) p.le).trans b
  have u := div_le_div_of_nonneg_right e p.le
  rw [mul_div_assoc] at u
  have r : (W.sub (J.inner a)).mass / ‖I.trace‖ ≤ exp (-(4*x)) := by
    apply (u.trans (mul_le_mul_of_nonneg_left b (exp_pos _).le)).trans
    rw [← exp_add,exp_le_exp]
    linarith
  apply Laws.reliable v p
  · refine (div_le_div_of_nonneg_right (difference_mass I (J.inner a) W) p.le).trans ?_
    rw [add_div,two_mul]
    exact add_le_add (d.trans (double_small v)) r
  refine (div_le_div_of_nonneg_right (replace_mass W (J.inner a)) p.le).trans ?_
  rw [add_div]
  have h := exp_le_exp.mpr (by linarith : -(4*x) ≤ x)
  have k : 2 ≤ exp x := by linarith only [v,add_one_le_exp x]
  rw [two_mul,exp_add]
  exact (add_le_add (r.trans h) z).trans (by nlinarith [exp_pos x])

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
