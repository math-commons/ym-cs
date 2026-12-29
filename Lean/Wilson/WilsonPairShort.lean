import WilsonShort
/-!
# The short prefix bound for a product with separate tilts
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


variable {o : ℕ} (D : Panel.Family N o)
variable {I : ℕ}

theorem short_pair (a : Ready s δ β) (g : 0 ≤ w₁)
    (u : 0 < i) (hb : b ≤ 1) (short : i ≤ I) (p : 1 ≤ β)
    (u₁ : Panel.Output C π₁ (repeatCode d n) w₁)
    (u₂ : Panel.Output D π₁ (repeatCode d o) w₁)
    (out : Panel.Output (C.combine D) π₁ (repeatCode d (n+o)) w₁)
    (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b) :
    J (expPoint t v) ≠ 0 ∧
      ‖jointRatio C π₁ D v‖ ≤ Real.exp (((n+o:ℕ):ℝ)/β₀ * earlyCost s δ w₁ d I) := by
  obtain ⟨_,_,_,_,f,q⟩ := out
  obtain ⟨_,y⟩ := extract (C.combine D) π₁ _ a g f.2.1
  refine ⟨(q.2.2 v z).1,?_⟩
  rw [jointRatio,← joint_factor]
  apply early_external _ π₁ _ a g y u v z hb f _ _ short p
  rw [fee_add,mul_add,jointRate]
  exact add_le_add (full_of_output C π₁ _ a g u₁) (full_of_output D π₁ _ a g u₂)

#print axioms short_pair
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
