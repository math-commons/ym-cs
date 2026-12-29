import LoopMarkedRawRead

/-!
# High-only substitution reads arbitrary bounded angle observables in the displacement frame
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}


variable (read : FieldSeries (rawRadius s δ) 1 ψ F)
include mv W src hb read

lemma raw_value (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    ev (rowAt (rawRow W δ) (highArgument (scaleHigh s) ε X) 0) F =
      ψ (displaced W ε X) := by
  have ht := high_unit src X hX
  have h := disk_row _ _ _ _ (raw_unit mv W src hb) _ 0 ht (by intro; simp)
  rw [raw_evaluation mv W X ht] at h ⊢
  have u : ∀ i, |rawPoint W s δ ε X i| ≤ 1 := by
    intro i
    simpa [rc] using h i
  have v : ‖rawPoint W s δ ε X‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simpa using u i)
  rw [← raw_exp W s (physical_disc src).2.1 X,← read _ v u]
  rfl

theorem raw_split (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    BoundMarks.value s ε X 0 (subst F (rawRow W δ)) = ψ (displaced W ε X) - ψ 1 := by
  obtain ⟨a,d,_⟩ := physical_disc src
  have z : (0 : Modes l M) ∈ Gibbs.box (Free l M) (δ/ε) := by
    rw [box_balls]
    intro i
    simpa using (div_pos d a).le
  have f := raw_value mv W src hb read 0 z
  have u : highArgument (scaleHigh s) ε (0:Modes l M) = 0 := by ext; simp [highArgument]
  have y : displaced W ε 0 = 1 := by
    funext i
    rw [link_value,map_zero,smul_zero,Colour.move_zero]
    rfl
  rw [u,y] at f
  rw [increment_actual _ _ _ _ _ src (raw_unit mv W src hb) X hX 0 (by intro; simp),
    increment,raw_value mv W src hb read X hX,f]

#print axioms raw_value
#print axioms raw_split
end YMCS.Torus.WilsonLoop.Marked.Ball
