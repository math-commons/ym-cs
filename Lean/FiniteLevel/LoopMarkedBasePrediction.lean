import LoopMarkedBaseDifference
/-!
# A joint comparison on the whole angular chart for separated test families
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

variable {o : ℕ} (D : Panel.Family N o) {μ κ α : ℝ}
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (z : ∀ j k : Fin o, Choice D.rule j k)
    (sp : Reach C w σ μ κ) (sq : Reach D z σ μ κ)
    (cw : ∀ j k, (w j k).claimed) (cz : ∀ j k, (z j k).claimed)
    (bound : μ ≤ σ) (ok : 0 ≤ κ)
    (g : 0 ≤ w₁) (a : Ready s δ β) (po : 0 < b) (hb : b ≤ 1)
    (lrg : 2 ≤ l.val) (mu : 0 < μ)
    {B₁ B₂ : ℝ} (n₁ : 0 ≤ B₁) (n₂ : 0 ≤ B₂)
    {u₁ : Fin n → Axis} {u₂ : Fin o → Axis}
    (m₁ : Multiplicity C.origin u₁ B₁) (m₂ : Multiplicity D.origin u₂ B₂)
    (j₁ : C.valid) (j₂ : D.valid)
    (cross : Across C D l i σ α)
    (rp : Room s δ w₁ β d μ (offset κ μ σ) (B₁+B₂) i)
variable [NeZero n] [NeZero o] (out : Available π₁ d (B₁+B₂) w₁)

def Prediction (c : ℝ) :=
  ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
  ‖adjusted C π₁ v - stationary C π₁ v‖ ≤ Real.exp (n/β₀*c)-1 ∧
  ‖adjusted D π₁ v - stationary D π₁ v‖ ≤ Real.exp (o/β₀*c)-1 ∧
  ‖jointRatio C π₁ D v - stationary C π₁ v * stationary D π₁ v‖ ≤
    Real.exp (((n+o:ℕ):ℝ)/β₀*c)-1

include sp sq cw cz bound g a po hb lrg mu n₁ n₂ m₁ m₂ j₁ j₂ cross rp out in
theorem compare :
    Prediction C π₁ D (excess s δ w₁ d μ (offset κ μ σ) (B₁+B₂) (creditAt σ α)) := by
  have y := mu.le.trans bound
  have t₁ : Multiplicity C.origin u₁ (B₁+B₂) :=
    fun j x => (m₁ j x).trans (le_add_of_nonneg_right n₂)
  have t₂ : Multiplicity D.origin u₂ (B₁+B₂) :=
    fun j x => (m₂ j x).trans (le_add_of_nonneg_left n₁)
  have x₁ := combine_count C D m₁ m₂
  obtain ⟨u,h,p,q⟩ := unite (hσ:=y) C D w z sp sq cw cz bound cross
  have k := add_nonneg n₁ n₂
  have f₁ : Distant C w l i σ α := ⟨cross.1,fun j k x => (x (cw j k)).elim⟩
  have f₂ : Distant D z l i σ α := ⟨cross.1,fun j k x => (x (cz j k)).elim⟩
  have c := from_input C π₁ _ a g po hb w mu lrg t₁ k sp f₁ rp (out _ C j₁ _ t₁)
  have f := from_input D π₁ _ a g po hb z mu lrg t₂ k sq f₂ rp (out _ D j₂ _ t₂)
  have x := from_input _ π₁ _ a g po hb u mu lrg x₁ k p q rp
    (out _ _ (combine_valid C D j₁ j₂) _ x₁)
  intro v r
  exact ⟨Control.predict_solo C π₁ _ a g hb w mu lrg t₁ k sp f₁ rp c cw v r,
    Control.predict_solo D π₁ _ a g hb z mu lrg t₂ k sq f₂ rp f cz v r,
    Control.predict_pair C π₁ D _ u h (c.realized C π₁ _ w) (f.realized D π₁ _ z) a g hb
      mu lrg x₁ k p q rp x v r⟩

#print axioms Prediction
#print axioms compare
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

