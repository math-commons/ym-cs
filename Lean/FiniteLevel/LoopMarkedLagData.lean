import LoopMarkedLagZone
/-!
# Same within-trace renormalization and a mesh-dependent bound for both lag regimes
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
    (rp : Room s δ w₁ β d μ (offset κ μ σ) (B₁+B₂) i)
variable {S j : ℕ} (h : (l.val:ℝ)^i ≤ S) (x : j < S) (sep : Lag C D l i σ j)

include sp sq cw cz bound mu lrg h x sep in
theorem lag_geometry :
    ∃ (u : ∀ j k, Choice (C.combine D).rule j k) (a₀ : ℝ),
      Within (n:=n) (o:=o) u ∧
      Geometry (C.combine D) u μ (offset κ μ σ) π₁ a₀ ∧ coupon a₀ ≤ zone σ S j := by
  have s₁ := mu.trans_le bound
  by_cases y : j = 0
  · subst j
    have t := both (hσ:=s₁.le) C D w z sp sq cw cz bound
    unfold localCase at t
    choose u hu g₀ using t
    have r : Reach (C.combine D) u σ μ κ := ⟨sp.1,g₀⟩
    exact ⟨u,-(i:ℝ),hu,at_contact _ π₁ u mu lrg r (by linarith),contact_coupon s₁ lrg h⟩
  obtain ⟨u,t,r,b⟩ := unite (hσ:=s₁.le) C D w z sp sq cw cz bound
    (Lag.across C s₁ h x D sep (Nat.pos_of_ne_zero y))
  exact ⟨u,creditAt σ (fraction σ/zoom S j),t,initial _ π₁ _ lrg mu r b,
    (zoom_coupon s₁ x).le⟩

include a g in
lemma loss_nn (n : ℕ) (d : ℕ+) (l₀ : 0 < β₀) : 0 ≤ loss n s δ w₁ β₀ d :=
  mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two (coefficient_nn d))
    (row_nn s a.cut zero_lt_one g))

#print axioms lag_geometry
#print axioms loss_nn
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

