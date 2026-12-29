import TowerExact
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

def Estimates (p : Setup l τ k) (γ D F : ℝ) (n : ℕ) (M : Shape) (x : ℝ) (W : Field M → ℂ) :=
  Integrable (W) (prior M) ∧ (∫ U, W U ∂prior M) ≠ 0 ∧
  ∃ I J : Laws M, Run (source l k M F n) I J ∧ I.trace = (source l k M F n).trace ∧
    ReadAt p γ D M F n J ∧ J.a 1 ≠ 0 ∧
    ‖1 - removed l k F n J * (∫ U, W U ∂prior M)‖ ≤ 2*exp (-(4*x)) ∧
    ∀ f : Field M → ℂ, Measurable f → (∀ U, ‖f U‖ ≤ 1) →
      ‖I.normalizedProbe f - (∫ U, f U * W U ∂prior M)/(∫ U, W U ∂prior M)‖ ≤ exp (-x)

lemma expose {W : Field M → ℂ} {I : Laws M} (u : ReadAt p γ D M F n J)
    (w : J.a 1 ≠ 0) (q : Run (source l k M F n) I J) (t : I.trace = (source l k M F n).trace)
    (h : Integrable (W) (prior M))
    (r : I.Reliable (scaledLaw J _ h) x) :
    Estimates p γ D F n M x W := by
  have i := r.1
  rw [scaled_trace] at i
  refine ⟨h,right_ne_zero_of_mul i,I,J,q,t,u,w,?_,?_⟩
  · have y := r.2.1
    rw [scaled_trace,t] at y
    rw [norm_sub_rev,removed,div_mul_eq_mul_div]
    exact y
  intro f b c
  have y := r.2.2 f b c
  have hp : (scaledLaw J W h).normalizedProbe f =
      (∫ U, f U * W U ∂prior M)/(∫ U, W U ∂prior M) := by
    rw [Laws.normalizedProbe,scaled_trace,Laws.probe]
    simp only [scaledLaw,mul_left_comm (f _) (J.a 1)]
    rw [integral_const_mul,mul_div_mul_left _ _ w]
  rwa [hp] at y

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
