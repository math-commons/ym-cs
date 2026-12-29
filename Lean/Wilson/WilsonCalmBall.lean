import WilsonCalmNoise
/-!
# Closing the deterministic test with terminal ball representatives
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



open Combined.Axial
variable {I : ℕ} {θ B : ℝ} {bad : Set (Field M)}
def SmallReps (t b B : ℝ) (bad : Set (Field M)) :=
  ∀ Y ∈ tube M t b, Y ∉ bad →
    ∃ (g : Frames M) (v : AngleSlot M → ℝ), ‖v‖ ≤ b ∧ expPoint t v = rotate g Y ∧ ‖v‖ ≤ B

lemma full_reps (t b : ℝ) (bad : Set (Field M)) : SmallReps t b b bad := by
  intro Y y _
  obtain ⟨g,v,z,k⟩ := enter_iff.mp y
  have t : ‖v‖ ≤ b := by simpa using z
  exact ⟨g,v,t,k,t⟩

theorem calm_ball (P : Contour N) (p : 0 < b) (hb : b ≤ 1) (u : 0 < i)
    (cw : 0 ≤ w₁) (f : 0 < β₀) (h : 1 ≤ β)
    (out : Panel.Output (Panel.single P) π₁ (Panel.repeatCode d _) w₁)
    (cold : Ceiling P.word.length s δ w₁ β₀ d σ I θ)
    (hit : SmallReps t b B bad) :
    Calm (Panel.single P) π₁ (noise P.word.length s δ w₁ β₀ β d (σ/2) (2*σ) 4 σ)
      bad (Real.exp θ - 1 + variation P.word.length l w₁ i B) := by
  intro Y y yn
  obtain ⟨g,v,k,a,z⟩ := hit Y y yn
  refine ⟨g,v,k,a,add_le_add (cold.noise_le f h (norm_nonneg _) (k.trans hb)) ?_⟩
  exact (station_estimate π₁ P _ p u v k out).trans (variation_mono cw (norm_nonneg v) z)

#print axioms SmallReps
#print axioms full_reps
#print axioms calm_ball
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
