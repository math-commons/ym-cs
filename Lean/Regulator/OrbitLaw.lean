import OrbitDensity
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

def scaledLaw (J : Laws M) (f : Field M → ℂ) (h : Integrable f (prior M)) : Laws M :=
  ⟨fun U => J.a 1 * f U,J.e,J.p,h.const_mul _,J.ie,J.ip⟩

def capProbe (p : Setup l τ k) (γ D F : ℝ) (n : ℕ) (M : Shape) (f : Field M → ℂ) :=
  (∫ U, f U * periodicCap p γ D F n M U ∂prior M) / periodicZ p γ D F n M

lemma scaled_trace (J : Laws M) (f : Field M → ℂ) (h : Integrable f (prior M)) :
    (scaledLaw J f h).trace = J.a 1 * ∫ U, f U ∂prior M :=
  integral_const_mul _ _

lemma scaled_probe (h : Integrable (periodicCap p γ D F n M) (prior M))
    (e : J.a 1 ≠ 0) (f : Field M → ℂ) :
    (scaledLaw J (periodicCap p γ D F n M) h).normalizedProbe f =
      capProbe p γ D F n M f := by
  rw [Laws.normalizedProbe,scaled_trace,Laws.probe,capProbe,periodicZ]
  simp only [scaledLaw,mul_left_comm (f _) (J.a 1)]
  rw [integral_const_mul,mul_div_mul_left _ _ e]

lemma scaled_change (J : Laws M) (f : Field M → ℂ) (h : Integrable f (prior M))
    (q : ∀ U, ‖J.a 1 * f U - (J.inner p.r₀).a U‖ ≤ a * ‖J.a U‖) :
    ((scaledLaw J f h).sub (J.inner p.r₀)).mass ≤ a * J.mass := by
  have z := integral_mono ((scaledLaw J f h).sub (J.inner p.r₀)).ia.norm
    (J.ia.norm.const_mul a) q
  rwa [integral_const_mul] at z

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
