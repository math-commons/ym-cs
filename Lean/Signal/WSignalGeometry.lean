import WSignalConditional
/-!
# Uniform exchange remainder for a genuine marked plan at every real terminal angle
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
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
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

variable {V : Fin n → Chart M t b} {T K₁ : Series (Var M r)}
    {X : Fin r → Series (Fin r)} (a : Ready s δ β) (g : 0 ≤ w₁)
    {R : Fin i → MatrixAt n} (y : Exact C π₁ e w₁ X R)
    (u : 0 < i) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (small : 3 * rowFee s δ β₀ w₁ / 2 ≤ 1)
    (f : Panel.history C π₁ e w₁ V T K₁ X)
variable {μ κ a₀ η : ℝ} {ub : Fin n → Axis}
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (geo : Geometry C w μ κ π₁ a₀)
    (po : 0 < b) (vl : ‖v‖ ≤ η)
    (rp : Room s δ w₁ β d μ κ B₀ i)

def exchangeError (n r i : ℕ) (d : ℕ+) (s : Scale l m H) (δ w₁ β₀ β μ κ B₀ η H₀ : ℝ) :=
  let L := rowFee s δ β₀ w₁
  let T₀ := 3*unitBound l μ κ B₀ L i
  Rod.externalPrice (balancedPrice n d L T₀) (2*(coefficient d*T₀)) (coefficient d*H₀)
    (n * (η*last d l w₁ i) + (r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁))

include a g y z hb f mu lrg multi b₀ geo po rp in
theorem signal_geometric (u₀ : Orthogonal C.rule w e R)
    {H₀ : ℝ} (r₀ : n * coupon a₀ * rowFee s δ β₀ w₁ ≤ H₀)
    (small : coefficient d*H₀ ≤ 1) :
    J (expPoint t v) ≠ 0 ∧
    ‖(Real.exp (PairSum.rate C.rule R w) : ℂ) * rawRatio C π₁ v -
      (C.rule.fn 1 + exchangeSecond e C.rule R w)‖ ≤
    exchangeError n r i d s δ w₁ β₀ β μ κ B₀ ‖v‖ H₀ := by
  obtain ⟨P,s₁,j,e₀⟩ := conditional_read C π₁ e y rp.live v z hb f po
  refine ⟨j,?_⟩
  rw [e₀]
  have t₀ := lt_of_lt_of_le (gain_pos s δ) a.active
  have l₀ := row_nn s a.cut (β₀:=β₀) (by rw [← π₁.scales]; positivity) g
  have cap := Room.safe π₁ g rp (η:=0) zero_le_one
  rw [allowance,zero_mul,zero_add] at cap
  have s₂ := half_discount π₁ rp.time rp.paid
  let T₀ := 3*unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i
  have rows (x : Fin n) : timeHalo C.rule R w x ≤ T₀ := by
    rw [← weighted_ofFn]
    exact (Chain.charges C π₁ w mu lrg multi b₀ l₀ geo y.1 x).2
  have price : Price e 1 C.rule R w :=
    ⟨y.small C π₁ e s₂,fun x => (blank_toll _ _ _ _ x rows).trans cap⟩
  have leak := Chain.coupon C π₁ w l₀ geo y.1
  rw [leakage_ofFn] at leak
  have cp := constant_nn b₀ l μ κ
  exact cleared e C.rule R w l₀ (show 0 ≤ T₀ by unfold T₀ unitBound; positivity)
    (y.rows C π₁ e) rows (leak.trans r₀) small price u₀ s₁

#print axioms exchangeError
#print axioms signal_geometric
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
