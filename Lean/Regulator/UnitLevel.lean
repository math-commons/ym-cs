import UnitGround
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

variable {cen : ℝ → ℕ → LawIndex → ℂ}
open Torus.ObservationGrid (SurfaceBound)
open Torus.Bridge.Chart (area)
lemma direction_size (v : α ≠ 0)
    (g : Adjacent A (α^volumeNat (reference n) * W (reference n)) (Complex.exp (x:ℂ))) :
    |log ‖α‖+levelPrice W n| * Forest.count (reference n) ≤ A+|x| := by
  have h := g.modulus (Complex.exp_ne_zero _)
  have y : W (reference n) ≠ 0 := right_ne_zero_of_mul (g.rev.live (Complex.exp_ne_zero _))
  rw [norm_mul,log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ v)) (norm_ne_zero_iff.mpr y),
    norm_pow,log_pow,cast_vol,Complex.norm_exp,Complex.ofReal_re,log_exp] at h
  have z := Forest.count_pos (reference n)
  rw [levelPrice,← abs_of_pos z,← abs_mul,abs_of_pos z,add_mul,div_mul_cancel₀ _ z.ne',
    mul_comm (log ‖α‖)]
  rw [abs_le] at h ⊢
  constructor <;> linarith [le_abs_self x,neg_le_abs x]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
