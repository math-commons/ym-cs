import QuotientMode
import PhaseBudget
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

variable {X : OutputSeries M} {Y : OutputSeries N} {i : LawIndex}


open YMCS.PeriodicCoefficient

def charged (p : Setup l τ k) (σ T : ℝ) := capPrice p * exp (-(σ*T/2))

lemma price_pos (p : Setup l τ k) : 0 < capPrice p :=
  lt_of_lt_of_le (by norm_num) (cap_large p).1

theorem LocalBound.mass (h : LocalBound s X Y (p.c/6) (charged p σ T))
    (q : QuantumRow p F J i X) (w : QuantumRow p F J' i Y) (d : ℕ) :
    YMCS.PeriodicCoefficient.total (p.c/6) (defectTerms s X Y) ≤
      (9*Forest.count M + 1)^d * charged p σ T + (p.c/6)^d * capPrice p := by
  have u := price_pos p
  have a : 0 ≤ p.c/6 := (div_pos p.room.live (by norm_num : (0:ℝ) < 6)).le
  have f := total_le _ a (by linarith [smaller p])
    (mul_nonneg u.le (exp_pos _).le) h.mode d
  rw [slot_size] at f
  exact f.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (defect_paid q w s) (pow_nonneg a _)))

def cutoffOrder (σ T S : ℝ) := ⌊σ*T/(4*(1+log S))⌋₊

lemma low_price {S : ℝ} (a : 1 ≤ S) (b : 0 ≤ σ*T) :
    S^cutoffOrder σ T S * charged p σ T ≤ capPrice p * exp (-(σ*T/4)) := by
  have c := log_nonneg a
  have j := Nat.floor_le (div_nonneg b (by positivity : 0 ≤ 4*(1+log S)))
  have v : (cutoffOrder σ T S:ℝ) * (4*(1+log S)) ≤ σ*T :=
    (le_div_iff₀ (by positivity : 0 < 4*(1+log S))).mp j
  rw [show S^cutoffOrder σ T S = exp (cutoffOrder σ T S * log S) by
    rw [exp_nat_mul,exp_log (by linarith : 0 < S)],charged,mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (price_pos p).le
  rw [exp_le_exp]
  linarith only [v,Nat.cast_nonneg (α := ℝ) (cutoffOrder σ T S)]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
