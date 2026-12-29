import UnitMeasure
import ScalarLeading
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
def unitReal (l : ℕ+) (k : ℤ) (cen : ℝ → ℕ → LawIndex → ℂ) (F : ℝ) (n : ℕ) :=
  log ‖normalizedCenter l k F n (cen F n .signed)‖

lemma norm_unit (e : Adjacent B α (β/Complex.exp (x:ℂ))) (q : β ≠ 0) :
    |log ‖α‖ - (log ‖β‖ - x)| ≤ B := by
  have m := e.modulus (div_ne_zero q (Complex.exp_ne_zero _))
  rwa [norm_div,log_div (norm_ne_zero_iff.mpr q)
    (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)),Complex.norm_exp,Complex.ofReal_re,
    log_exp] at m

lemma CommonScalar.surface (h : CommonScalar p γ D σ T₀ cen) (u : 0 < σ)
    (s : SurfaceBound k) : SurfacePrice p γ D (unitReal l k cen) := by
  intro a b
  obtain ⟨C,c,g⟩ := price_area l k s b
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [height u b T₀,eventually_ge_atTop p.B,g] with F d z y M v n J o
  have f := zero_lt_one.trans_le (p.large.trans z)
  obtain ⟨i,_,t⟩ := exists_min_image univ (fun j => (M j).val) univ_nonempty
  have w : SideFloor 1 (M i).val M := by
    intro j
    rw [one_mul]
    exact_mod_cast t _ (mem_univ j)
  obtain ⟨a₁,a₂,a₃⟩ := d _ (v i)
  have v₀ := h F z n .signed
  have v₁ := v₀.normal f a₁ (a₂.trans (exp_le_exp.mpr
    (by linarith only [mul_nonneg u.le (Nat.cast_nonneg (α := ℝ) (M i).val)]))) o w
  have v₂ := norm_unit v₁ (pow_ne_zero _ (div_ne_zero v₀.1 (Complex.exp_ne_zero _)))
  have v₃ : Forest.count M * exp (-(σ*(M i).val)) ≤ area M/F^2 := by
    rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (a₃.trans (inverse_floor M i)) (Forest.count_pos M).le
  rw [norm_pow,log_pow,cast_vol] at v₂
  have v₄ := y v n
  rw [price_source] at v₄
  rw [abs_le] at v₂ v₄ ⊢
  unfold unitReal
  unfold excess at v₂
  constructor <;> linarith only [v₂,v₃,v₄]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
