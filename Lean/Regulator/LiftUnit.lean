import LiftValue
import LiftFixed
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

def anchoredLog (p : Setup l τ k) (J : Laws M) : AngleBox M p.c → ℂ :=
  if h : ∃ P, Anchor p J P then h.choose else 0

lemma ReadAt.anchored (v : ReadAt p γ D M F n J)
    (w : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ) :
    Anchor p J (anchoredLog p J) := by
  have h := v.continuous w
  have x := RegularCover.anchored h.1 h.2
  rw [anchoredLog,dif_pos x]
  exact x.choose_spec

def perLog (p : Setup l τ k) (J : Laws M) (u : AngleBox M p.c) :=
  anchoredLog p J u/(Forest.count M:ℂ)

lemma unit_log {x y : ℂ} {t : ℝ}
    (e : ‖(s.degree:ℂ)*x - y‖ ≤ Forest.count N*t) :
    ‖x/(Forest.count M:ℂ) - y/(Forest.count N:ℂ)‖ ≤ t := by
  have u := Forest.count_pos M
  have v := Forest.count_pos N
  have z : ((Forest.count N:ℝ):ℂ) = s.degree * (Forest.count M:ℂ) := by
    rw [mul_comm]
    exact_mod_cast s.size
  have vn : 0 < ‖(Forest.count N:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_of_nonneg v.le]
    exact v
  rw [← mul_le_mul_iff_right₀ vn,← norm_mul,mul_sub,
    mul_div_cancel₀ _ (by exact_mod_cast v.ne' : (Forest.count N:ℂ) ≠ 0),
    Complex.norm_real,Real.norm_of_nonneg v.le]
  rw [show (Forest.count N:ℂ)*(x/(Forest.count M:ℂ)) = s.degree*x by
    rw [z,mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast u.ne' : (Forest.count M:ℂ) ≠ 0)]]
  exact e

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
