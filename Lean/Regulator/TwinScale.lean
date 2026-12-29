import TwinTransfer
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

lemma target_radius (v : 0 < V) (j : 0 < σ) (C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ 54*a^3 ≤ V ∧ |C| * (54*a^3) ≤ σ*a/2 := by
  let r := min 1 (min (V/54) (σ/(108*(|C|+1))))
  have p : 0 < r := by unfold r; positivity
  have f : r ≤ 1 := min_le_left _ _
  have h : r ≤ V/54 := (min_le_right _ _).trans (min_le_left _ _)
  have d : r ≤ σ/(108*(|C|+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have q : r^3 ≤ r := pow_le_of_le_one p.le f (by decide)
  have z : r^3 ≤ r^2 := by nlinarith [mul_le_mul_of_nonneg_left f (sq_nonneg r)]
  rw [le_div_iff₀ (by positivity)] at d
  refine ⟨r,p,by linarith,?_⟩
  linarith only [mul_le_mul_of_nonneg_left z (abs_nonneg C),
    mul_le_mul_of_nonneg_right d p.le,sq_nonneg r]

def coverCost (V σ F : ℝ) :=
  2*(V*F^3*(2*exp (-(σ*F))))

lemma cover_decay (V : ℝ) (q : 0 < σ) :
    Tendsto (coverCost V σ) atTop (𝓝 0) := by
  have w := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 σ q).const_mul (4*V)
  simp only [mul_zero,neg_mul] at w
  refine w.congr fun F => ?_
  rw [coverCost,show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
  ring

lemma enough_side (j : 0 < σ) (q : 0 < a) :
    ∀ᶠ F : ℝ in atTop, F ≤ exp (σ*(a*F)/2) := by
  have e := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (σ*a/2) (by positivity)
  filter_upwards [e.eventually (ge_mem_nhds zero_lt_one)] with F t
  rw [rpow_one,neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at t
  rwa [show σ*a/2*F = σ*(a*F)/2 by ring] at t

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
