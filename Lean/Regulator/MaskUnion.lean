import MaskCenter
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

lemma whole_good {W : Laws N} {I J : Laws M}
    (r : Run W I J) (w : W.good) : I.good := by
  induction r with
  | start => exact w
  | step _ _ hs ih => exact Laws.holds ih _ hs

lemma face_allowance (hl : 32 ≤ l.val) (h : 0 < ρ) (V : ℝ) :
    ∀ᶠ F : ℝ in atTop, ∀ M, Forest.count M ≤ V*F^3 →
      3*Forest.count M*exp (-(ρ*F)) ≤ exp (-(Forest.rejectionRate l ρ*F)) := by
  have t : (32:ℝ) ≤ l.val := by exact_mod_cast hl
  have h₁ : Forest.rejectionRate l ρ ≤ ρ/2 := by
    unfold Forest.rejectionRate
    rw [div_le_iff₀ (by positivity : (0:ℝ) < l.val)]
    nlinarith
  filter_upwards [polynomial (half_pos h) (3*V) 3,eventually_ge_atTop (0:ℝ)] with F u b M v
  rw [mul_assoc] at u
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left v (by norm_num)).trans u) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h₁ b]

lemma rare_cap (hl : 32 ≤ l.val) (h : 0 < ρ) (v : ℝ) (ha : 0 < a)
    (rg : RateRange p m ρ) :
    ∀ᶠ F : ℝ in atTop, ∀ M, WindowSize a v F M → ∀ n {N} {W : Laws N} {I J : Laws M},
      Forest.ForwardHistory l τ p.r₀ p.r₀ k n F W I J →
      Run W I J → W.good → W.positive →
      (Forest.exterior M p.r₀).rare W I (Forest.rejectionRate l ρ*F) := by
  filter_upwards [face_allowance hl h v,rg.1,higher (↑(2*m.val : ℕ)) ha]
    with F b r t M z n N W I J chain run g w
  have tall : Tall (2*m.val) M := fun i => by exact_mod_cast t.trans (z.1 i)
  have one : Tall m.val M := fun i => by have := tall i; omega
  exact ((r n chain one).2 tall).all (whole_good run g) w p.small.le (b M z.2)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
