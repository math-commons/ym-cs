import LoopMarkedCoverDualControl
/-!
# The physical chart germ fixes both the whitening and the tangent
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

lemma whitening {F : Space2 l M → ℝ} (B D : Form F) : B = D := by
  have e : B.op = D.op := by
    apply LinearMap.ext
    exact YMCS.HighForm.conjugate (R := LinearIsometryEquiv.refl ℝ (Space2 l M))
      D.symm B.symm D.second B.second (Eventually.of_forall fun _ => rfl)
  cases B
  cases D
  simp only at e
  cases e
  rfl

lemma equal_row (v : 0 < ε) (d₀ : 0 < δ)
    {W Z : CoreForm E t 0} {A B : Chart (fine l M) t b} {P Q : Model l M ε δ}
    (a : Chart.Fits W A P) (b : Chart.Fits Z B Q)
    (e : A.value = B.value) : P.p = Q.p := by
  obtain rfl := whitening W Z
  apply Model.unique _ _ v (div_pos d₀ v)
  intro X h
  rw [a X h,b X h,e]

#print axioms whitening
#print axioms equal_row
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

