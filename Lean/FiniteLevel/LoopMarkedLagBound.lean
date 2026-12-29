import LoopMarkedLagData
/-!
# Actual powered readings from the selected signed ledger at every lag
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
variable [NeZero n] [NeZero o] (out : Available π₁ d (B₁+B₂) w₁)
variable {S j : ℕ} (h : (l.val:ℝ)^i ≤ S) (x : j < S) (sep : Lag C D l i σ j)

def budgetAt (n : ℕ) (s : Scale l m H) (δ w₁ β₀ β : ℝ) (d : ℕ+)
    (μ κ B₀ r σ : ℝ) (S j : ℕ) :=
  Real.exp (exponent n s δ w₁ β₀ β d μ κ B₀ r + loss n s δ w₁ β₀ d * zone σ S j)

omit [NeZero n] in
include a g in
lemma observed {q : ℕ} (e : Fin q ≃ Fin (4*n) × Fin d.val)
    (p : Panel.Output C π₁ e w₁) : ∃ P, Realized C π₁ P := by
  obtain ⟨_,_,_,_,f,_⟩ := p
  obtain ⟨P,y⟩ := extract C π₁ e a g f.2.1
  exact ⟨P,w₁,y.1⟩

include sp sq cw cz bound g a po hb lrg mu n₁ n₂ m₁ m₂ j₁ j₂ rp out h x sep in
theorem lag_value (v : AngleSlot M → ℝ) (tv : ‖v‖ ≤ b) :
    J (expPoint t v) ≠ 0 ∧
    ‖jointRatio C π₁ D v‖ ≤
      budgetAt (n+o) s δ w₁ β₀ β d μ (offset κ μ σ) (B₁+B₂) ‖v‖ σ S j := by
  have t₁ : Multiplicity C.origin u₁ (B₁+B₂) :=
    fun j x => (m₁ j x).trans (le_add_of_nonneg_right n₂)
  have t₂ : Multiplicity D.origin u₂ (B₁+B₂) :=
    fun j x => (m₂ j x).trans (le_add_of_nonneg_left n₁)
  have x₁ := combine_count C D m₁ m₂
  obtain ⟨u,y,w₀,geo,q⟩ := lag_geometry C π₁ D w z sp sq cw cz bound lrg mu h x sep
  have u₁ := observed C π₁ g a _ (out _ C j₁ _ t₁)
  have u₂ := observed D π₁ g a _ (out _ D j₂ _ t₂)
  have c := coarse C π₁ D _ u w₀ u₁ u₂ a g po hb mu lrg x₁ (add_nonneg n₁ n₂) geo rp
    (out _ _ (combine_valid C D j₁ j₂) _ x₁) v tv
  have b₀ : 0 < β₀ := by
    have b' := lt_of_lt_of_le zero_lt_one rp.time
    rw [← π₁.scales]
    positivity
  exact ⟨c.1,c.2.trans (Real.exp_le_exp.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left q (loss_nn g a _ _ b₀))))⟩

#print axioms budgetAt
#print axioms observed
#print axioms lag_value
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

