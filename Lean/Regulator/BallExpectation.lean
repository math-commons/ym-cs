import SourceSeries

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)
open MeasureTheory
open YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
variable (G : RootIndex l M → HighSeries l M)
variable {P : Parameters} {C : ℝ}
variable (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure]
    {τ : ℝ} {V : Field M} {U : Field (fine l M)}
    (W : Form (bare l M τ energy V U)) {β : ℝ} {k : ℤ}

open YMCS.Conditioned


omit [μ.IsAddHaarMeasure] in
lemma law_ae (r : ℝ) : ∀ᵐ X ∂YMCS.Conditioned.law μ r, ‖X‖ ≤ r := by
  have p : ∀ᵐ X ∂μ.restrict (Metric.closedBall 0 r), ‖X‖ ≤ r := by
    simpa using (ae_restrict_mem (μ := μ) (measurableSet_closedBall
      (x := (0:Colour.Triple)) (ε := r)))
  apply Measure.ae_smul_measure _ _
  exact p.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

lemma product_ae {r : ℝ} (h : 0 < r) :
    ∀ᵐ X : Modes l M ∂product μ r, ∀ i, ‖X i‖ ≤ r := by
  letI := prob μ h
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Free l M => YMCS.Conditioned.law μ r) i).quasiMeasurePreserving.ae
    (law_ae μ r)

variable [LinearOrder (Free l M)]
def onMask (A : Finset (Free l M)) (X : Modes l M) : Modes l M :=
  fun i => if i ∈ A then X i else 0

def expectation (W : Form (bare l M τ energy V U)) (β : ℝ) (k : ℤ)
    (t δ : ℝ) (A : Finset (Free l M)) :=
  ∫ X, varying W (density β k) t (onMask A X) ∂product μ (δ/t)

theorem exact_mask (b : Represents s W β k (allowed s) G)
    (a : Tuning s (dataPrice s τ k (allowed s)) P) (t : OutputUnits β l P.t)
    (A : Finset (Free l M)) :
    YMCS.Occurrence.actual (vertices s G) P μ A (fun _ => 1) =
      expectation μ W β k P.t P.δ A := by
  have r := reads_regulator s G W b a t
  apply integral_congr_ae
  filter_upwards [product_ae (l := l) (M := M) μ (div_pos (P.tp.trans_le P.td) P.tp)] with X hx
  have h : keep P A X = onMask A X := by
    funext i
    simp only [keep,onMask,Input.clip,if_pos (hx i)]
  change Complex.exp (YMCS.PatchLaw.exponent (vertices s G) P A (fun _ => 1) X) = _
  rw [YMCS.OutputRow.masked _ _ (physical_vertices s G),r.2 _ (kept _ _ _),h]


end
end YMCS.Torus.Vacuum.Slice
