import MaskRange
import TorusPressure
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

/-- The free determinant at the identity is one part of the removed
complex number. No complex logarithm enters the subtraction. -/
def removed (l : ℕ+) (k : ℤ) (F : ℝ) (n : ℕ) (J : Laws M) :=
  J.a 1 / (source l k M F n).trace

def reducedAt (p : Setup l τ k) (J : Laws M) (U : Field M) :=
  (Laws.flatSet M p.r₀).indicator (fun V => J.a V / J.a 1) U

def reducedZ (p : Setup l τ k) (J : Laws M) :=
  ∫ U, reducedAt p J U ∂prior M

lemma reduced_formula (p : Setup l τ k) (J : Laws M) :
    reducedZ p J = (J.inner p.r₀).trace / J.a 1 := by
  rw [reducedZ,Laws.inner_trace,← integral_div]
  exact integral_indicator (Laws.visible M p.r₀)

def rawLog (l : ℕ+) (k : ℤ) (M : Shape) (F : ℝ) (n : ℕ) :=
  log (Z (inputGrid l n M) (F*l.val^n) k).re

lemma DataAt.raw {J : Laws M} (h : DataAt p γ D D' A d M F n J) (f : 0 < F) :
    rawLog l k M F n + log ‖removed l k F n J‖ = log ‖J.a 1‖ := by
  have u : (Z (inputGrid l n M) (F*l.val^n) k).re = ‖(source l k M F n).trace‖ :=
    (Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k _).symm
  rw [rawLog,u,removed,norm_div,log_div (norm_ne_zero_iff.mpr h.2.1.1)
    (source_pos l k _ f n).ne']
  ring

lemma DataAt.cap {J : Laws M} (h : DataAt p γ D D' A d M F n J) :
    ‖1-removed l k F n J * reducedZ p J‖ ≤ 2*exp (-(d/8*F)) ∧
      ‖removed l k F n J‖ ≤ chargeAt p D' A F M := by
  obtain ⟨_,live,x,_,_,I,_,e,y⟩ := h
  refine ⟨?_,by rwa [removed,norm_div]⟩
  rw [norm_sub_rev,reduced_formula,removed,div_mul_div_comm,mul_comm (J.a 1),
    mul_div_mul_right _ _ live.1,show d/8*F = 4*(d/32*F) by ring]
  have z := y.2.1
  rw [e] at z
  exact z

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
