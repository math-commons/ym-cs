import RectAbsorb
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

lemma affordable (l : ℕ+) (p : 0 < σ) (δ γ K Z : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      δ^2*exp (σ*T/2) ≤ exp (σ*T) ∧ 4 ≤ σ*T ∧
      32*Comparison.multiplicity l*(δ^2*exp (σ*T/2)) ≤ exp (σ*T) ∧
      6*Comparison.multiplicity l ≤ exp (σ*T) ∧
      Comparison.multiplicity l*K*highShell l (γ/2) ≤ exp (σ*T) ∧
      (l.val:ℝ)^3 ≤ exp (σ*T) ∧ Z ≤ exp (σ*T) ∧ T ≤ exp (σ*T/2) := by
  let C := Comparison.multiplicity l
  have q : 0 < σ/2 := by positivity
  filter_upwards [higher 4 p,polynomial q (δ^2) 0,
    polynomial q (32*C*δ^2) 0,polynomial p (6*C) 0,
    polynomial p (C*K*highShell l (γ/2)) 0,polynomial p ((l.val:ℝ)^3) 0,polynomial p Z 0,
    polynomial q 1 1] with T y w u b z d r i
  rw [div_mul_eq_mul_div] at w u i
  simp only [pow_zero,pow_one,mul_one,one_mul] at w u b z d r i
  have g (v : ℝ) (a : v ≤ exp (σ*T/2)) : v*exp (σ*T/2) ≤ exp (σ*T) :=
    (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans_eq
      (by rw [← exp_add,add_halves])
  exact ⟨g _ w,y,by rw [← mul_assoc]; exact g _ u,b,z,d,r,i⟩

lemma follow {T : ℝ} (z : 4 ≤ σ*T) (w : F ≤ exp (σ*T/2)) (l : ℕ+) :
    F*l.val ≤ exp (σ*(T*l.val)/2) := by
  refine (mul_le_mul_of_nonneg_right w (Nat.cast_nonneg _)).trans ?_
  rw [show σ*(T*l.val)/2 = σ*T/2 + (σ*T/2)*(l.val-1) by ring,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have u : (1:ℝ) ≤ l.val := by exact_mod_cast l.property
  exact le_trans (by nlinarith) (add_one_le_exp _)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
