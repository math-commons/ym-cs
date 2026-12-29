import UnitScale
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

variable {α β δ ζ : ℂ} {S h : ℝ}

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

def ratioUnit (σ : ℝ) := exp (-(σ/2))

lemma ratioUnit_pos (σ : ℝ) : 0 < ratioUnit σ := exp_pos _

lemma ratioUnit_small (u : 0 < σ) : ratioUnit σ < 1 := by
  rw [ratioUnit,exp_lt_one_iff]
  linarith

lemma ratioUnit_power (σ : ℝ) (n : ℕ) :
    ratioUnit σ ^ n = exp (-(σ*n/2)) := by
  rw [ratioUnit,← exp_nat_mul]
  congr 1
  ring

theorem shifts_small (u : 0 < σ) : ∀ᶠ n : ℕ in atTop,
    scaleCharge σ n ≤ ratioUnit σ ^ n ∧ shiftCharge σ n ≤ ratioUnit σ ^ n := by
  have a := polynomial (half_pos u) (128*3^3*4^3) 6
  filter_upwards [tendsto_natCast_atTop_atTop.eventually a,eventually_ge_atTop 1] with n g j
  have e : (1:ℝ) ≤ n := by exact_mod_cast j
  rw [ratioUnit_power]
  have m : (n+2:ℝ)^3 ≤ (3*n)^3 := by gcongr; linarith
  have t : (n+3:ℝ)^3 ≤ (4*n)^3 := by gcongr; linarith
  have b : shiftCharge σ n ≤ exp (-(σ*n/2)) := by
    unfold shiftCharge scaleCharge
    calc
      _ ≤ 8*(4*n:ℝ)^3*(16*(3*n:ℝ)^3*exp (-(σ*n))) := by gcongr
      _ = (128*3^3*4^3*n^6:ℝ)*exp (-(σ*n)) := by ring
      _ ≤ exp (σ/2*n)*exp (-(σ*n)) := mul_le_mul_of_nonneg_right g (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  refine ⟨le_trans ?_ b,b⟩
  have v := one_le_pow₀ (show 1 ≤ (n+3:ℝ) by linarith) (n := 3)
  exact le_mul_of_one_le_left (by unfold scaleCharge; positivity) (by linarith)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
