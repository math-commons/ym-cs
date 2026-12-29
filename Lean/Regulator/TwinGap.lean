import TwinSquare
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

lemma Nearest.dom {f : AngleBox M p.c → ℂ}
    (v : Nearest p J f a) (q : SectionOn p M) (b : 0 ≤ a) (U : Field M) :
    ‖glue p f U - reducedAt p J U‖ ≤ a*‖J.a U‖/‖J.a 1‖ := by
  by_cases h : Forest.flat p.r₀ U
  · have e := And.intro h (q.has h)
    have x := v U h _ e.2.choose_spec
    rw [glue,dif_pos e]
    apply x.trans
    rw [reducedAt,Set.indicator_of_mem (show U ∈ Laws.flatSet M p.r₀ from h),
      norm_div,mul_div_assoc]
  rw [outside h,reducedAt,Set.indicator_of_notMem (show U ∉ Laws.flatSet M p.r₀ from h),
    sub_zero,norm_zero]
  positivity

def rootZ (p : Setup l τ k) (s : Rect M N) (J' : Laws N) :=
  ∫ U, glue p (halfValue p s J') U ∂prior M

lemma Nearest.integral {f : AngleBox M p.c → ℂ}
    (v : Nearest p J f a) (q : SectionOn p M) (b : 0 ≤ a) (h : Measurable (glue p f)) :
    Integrable (glue p f) (prior M) ∧
      ‖(∫ U, glue p f U ∂prior M) - reducedZ p J‖ ≤ a*J.mass/‖J.a 1‖ := by
  have j := reduced_integrable p J
  have m := (J.ia.norm.const_mul a).div_const ‖J.a 1‖
  have i : Integrable (fun U => glue p f U - reducedAt p J U) (prior M) :=
    m.mono' (h.aestronglyMeasurable.sub j.aestronglyMeasurable)
      (Eventually.of_forall (v.dom q b))
  have g : Integrable (glue p f) (prior M) := by
    simpa only [← Pi.sub_def,sub_add_cancel] using i.add j
  refine ⟨g,?_⟩
  rw [reducedZ,← integral_sub g j]
  have w := integral_mono i.norm m (v.dom q b)
  rw [integral_div,integral_const_mul] at w
  exact (norm_integral_le_integral_norm _).trans w

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
