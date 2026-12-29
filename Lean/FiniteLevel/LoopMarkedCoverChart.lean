import LoopMarkedCoverRadial
/-!
# The terminal filler is proportional to the real coarse angle
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

lemma source_zero (D : Chart M t b) (hb : 0 ≤ b) (a c : Color) :
    ev 0 (D.source a c) = 0 := by
  rw [← rc_zero]
  refine (D.entry_read a c 0 (by simpa using hb) (by intro; simp)).trans ?_
  rw [Chart.entryValue,exp_zero,D.one]
  exact sub_self _

lemma stage_norm {D : AngleSlot N → Series (AngleSlot M)} (stage : Stage M N t b D)
    (A : Chart N t b) (g : 0 < b) (a c : Color) :
    ‖(stage.pull A).source a c‖ ≤ ‖A.source a c‖ := by
  rw [stage.source A g a c]
  have h := (AbsoluteComposition.controls (fun _ => ()) (le_refl (0:ℝ)) Set.univ
    (fun _ => ()) (A.source a c) D (fun _ => Set.mem_univ _)
    (fun j => (YMCS.ImplicitRows.flat _ _ _).le.trans (stage.row j))).2
  exact (boundNorm _ _).trans (by simpa using h)

lemma last_radius {V : Fin n → Chart (fine l M) t b}
    {D : AngleSlot (fine l M) → Series (AngleSlot M)} (stage : Stage M (fine l M) t b D)
    {q : Fin n → Site (fine l M)} (k : MatrixPrice l hσ q V w₁)
    (g : 0 < b) (v : AngleSlot M → ℝ) (y : ‖v‖ ≤ b) (j : Fin n) (a c : Color) :
    ‖(Ink.observed (stage.pull ∘ V) (expPoint t v) j - 1) a c‖ ≤ ‖v‖*w₁ := by
  change ‖(stage.pull (V j)).entryValue a c (expPoint t v)‖ ≤ _
  have d := unit_box (y.trans stage.room)
  rw [← (stage.pull (V j)).entry_read a c v y d]
  have q : ∀ i, ‖rc v i‖ ≤ ‖v‖ := fun i => by simpa [rc] using (norm_le_pi_norm v i)
  apply (radial _ _ (rc_unit d) (norm_nonneg v) q
    (source_zero (stage.pull (V j)) g.le a c)).trans
  exact mul_le_mul_of_nonneg_left
    ((stage_norm stage (V j) g _ _).trans ((boundNorm _ _).trans (k j a c))) (norm_nonneg _)

#print axioms source_zero
#print axioms stage_norm
#print axioms last_radius
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

