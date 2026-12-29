import OrbitReturn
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

lemma Nearest.estimate {f : AngleBox M p.c → ℂ} (v : Nearest p J f a)
    (r : SectionOn p M) (b : 0 ≤ a) (e : J.a 1 ≠ 0) (U : Field M) :
    ‖J.a 1 * glue p f U - (J.inner p.r₀).a U‖ ≤ a * ‖J.a U‖ := by
  have y : J.a 1 * reducedAt p J U = (J.inner p.r₀).a U := by
    by_cases d : U ∈ Laws.flatSet M p.r₀
    · simp only [reducedAt,Laws.inner,Set.indicator_of_mem d,mul_div_cancel₀ _ e]
    · simp only [reducedAt,Laws.inner,Set.indicator_of_notMem d,mul_zero]
  rw [← y,← mul_sub,norm_mul,mul_comm]
  exact (le_div_iff₀ (norm_pos_iff.mpr e)).mp (v.dom r b U)

lemma difference_mass (I J W : Laws M) :
    (I.sub W).mass ≤ (I.sub J).mass + (W.sub J).mass := by
  rw [Laws.mass,Laws.mass,Laws.mass,← integral_add (I.sub J).ia.norm (W.sub J).ia.norm]
  apply integral_mono (I.sub W).ia.norm ((I.sub J).ia.norm.add (W.sub J).ia.norm)
  intro U
  change ‖I.a U-W.a U‖ ≤ ‖I.a U-J.a U‖ + ‖W.a U-J.a U‖
  rw [norm_sub_rev (W.a U)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

lemma replace_mass (I J : Laws M) : I.mass ≤ (I.sub J).mass + J.mass := by
  rw [Laws.mass,Laws.mass,Laws.mass,← integral_add (I.sub J).ia.norm J.ia.norm]
  apply integral_mono I.ia.norm ((I.sub J).ia.norm.add J.ia.norm)
  intro U
  exact sub_le_iff_le_add.mp (norm_sub_norm_le (I.a U) (J.a U))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
