import LoopMarkedCoverSafe
/-!
# A depth-independent coarsest temperature and a minimum depth suffice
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

variable {μ κ a₀ η : ℝ} (g : 0 ≤ w₁) (d₀ : 0 < δ)
    (p : 0 < β₀) (h : 1 ≤ β)

structure Room (s : Scale l m H) (δ w₁ β : ℝ) (d : ℕ+) (μ κ B₀ : ℝ) (i : ℕ) : Prop where
  time : 1 ≤ β
  paid : 3*rowFee s δ 1 w₁ / 2 ≤ β
  halo : burden s δ w₁ d μ κ B₀ / β ≤ Real.log d.val / 4
  source : fillUnit l d w₁ / (l.val:ℝ)^i ≤ Real.log d.val / 4
  live : 0 < i

include π₁ g in
lemma Room.safe (p : Room s δ w₁ β d μ κ B₀ i) (v : η ≤ 1) :
    2 * allowance l d η w₁ μ κ B₀ (rowFee s δ β₀ w₁) i ≤ Real.log d.val := by
  rw [allowance_units π₁ d p.live]
  have x : 0 ≤ fillUnit l d w₁ / (l.val:ℝ)^i := by unfold fillUnit copies; positivity
  linarith only [(mul_le_of_le_one_left x v).trans p.source,p.halo]

theorem eventually_room (s : Scale l m H) (δ w₁ μ κ B₀ : ℝ) (d : ℕ+)
    (u : 2 ≤ l.val) (v : 2 ≤ d.val) :
    ∃ β₁ : ℝ, ∃ i₁ : ℕ, ∀ β : ℝ, β₁ ≤ β → ∀ i : ℕ, i₁ ≤ i → Room s δ w₁ β d μ κ B₀ i := by
  have x : 0 < Real.log d.val / 4 := div_pos (Real.log_pos (by exact_mod_cast
    (show 1 < d.val by omega))) (by norm_num)
  have z := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < l.val by exact_mod_cast
    (show 1 < l.val by omega))
  have e₁ : ∀ᶠ β : ℝ in atTop, 1 ≤ β ∧ 3*rowFee s δ 1 w₁ / 2 ≤ β ∧
      burden s δ w₁ d μ κ B₀ / β ≤ Real.log d.val / 4 :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      (((tendsto_const_nhds (x:=burden s δ w₁ d μ κ B₀)).div_atTop tendsto_id).eventually
        (ge_mem_nhds x)))
  have e₂ : ∀ᶠ i : ℕ in atTop, 0 < i ∧ fillUnit l d w₁ / (l.val:ℝ)^i ≤ Real.log d.val / 4 :=
    (eventually_gt_atTop _).and (((tendsto_const_nhds (x:=fillUnit l d w₁)).div_atTop z).eventually
      (ge_mem_nhds x))
  obtain ⟨β₁,y⟩ := eventually_atTop.1 e₁
  obtain ⟨i₁,r⟩ := eventually_atTop.1 e₂
  refine ⟨β₁,i₁,?_⟩
  intro β e i p
  exact ⟨(y β e).1,(y β e).2.1,(y β e).2.2,(r i p).2,(r i p).1⟩

#print axioms Room.safe
#print axioms eventually_room
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

