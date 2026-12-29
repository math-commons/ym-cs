import LoopMarkedBaseSquare
/-!
# Each inherited tag activity carries one terminal angle factor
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

lemma angular_gain (T : Series (Var M r)) (g : Inherited T)
    (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ 1) :
    ‖frozen (rc v) T‖ ≤ ‖T‖ * ‖v‖ := by
  have u (j) := freezeMap_cost (U:=Fin r) (rc v) (rc_unit (unit_box z)) j
  have c : ∀ j ∈ angular M r,
      cost (w (fun _ => ()) (le_refl (0:ℝ)) {()}) (freezeMap (Fin r) (rc v) j) ≤ ‖v‖ := by
    rintro _ ⟨i,rfl⟩
    simpa [freezeMap,atomCost,w,rc] using (norm_le_pi_norm v i)
  have y := Discount.cost_subst (fun _ => ()) (le_refl (0:ℝ)) (fun _ => ()) le_rfl {()}
    (fun _ => ()) T (freezeMap (Fin r) (rc v)) (angular M r)
    (by intro _ _; simp) u c g.2 (norm_nonneg _)
  rw [Set.image_singleton,YMCS.ImplicitRows.flat,YMCS.ImplicitRows.flat] at y
  exact y

#print axioms angular_gain
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

