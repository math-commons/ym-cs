import LoopMarkedCoverPhysical
/-!
# Source, predictor and inherited bills in physical units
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

def fillUnit (l d : ℕ+) (w₁ : ℝ) := copies d*(l.val:ℝ)*w₁

lemma fill_unit (d l : ℕ+) (w₁ : ℝ) (p : 0 < i) :
    last d l w₁ i = fillUnit l d w₁ / (l.val:ℝ)^i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [last,reduced,fillUnit,pow_succ,Nat.succ_sub_one]
  field_simp

lemma row_unit (s : Scale l m H) (δ β₀ w₁ : ℝ) :
    rowFee s δ β₀ w₁ = rowFee s δ 1 w₁ / β₀ := by
  unfold rowFee
  ring

lemma bill_unit (s : Scale l m H) (δ β₀ w₁ : ℝ) :
    chargeUnit s δ β₀ w₁ = chargeUnit s δ 1 w₁ / β₀ ∧
    fixed s δ β₀ w₁ = fixed s δ 1 w₁ / β₀ := by
  unfold chargeUnit fixed
  constructor <;> ring

include e in
lemma tag_count : (r : ℝ) = n*copies d := by
  have z := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at z
  rw [z,copies]
  push_cast
  ring

def billWeight (d : ℕ+) (s : Scale l m H) (δ w₁ : ℝ) :=
  copies d*(2*chargeUnit s δ 1 w₁ + fixed s δ 1 w₁)

include e p h g d₀ in
theorem tag_bound :
    r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁ ≤
    n/β₀ * billWeight d s δ w₁ := by
  have v := unit_nn (s:=s) p g d₀
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (div_le_self (mul_nonneg zero_le_two v) h) (Nat.cast_nonneg r)) le_rfl).trans ?_
  obtain ⟨u,z⟩ := bill_unit s δ β₀ w₁
  rw [u,z,tag_count e,billWeight]
  exact le_of_eq (by ring)

#print axioms fill_unit
#print axioms row_unit
#print axioms bill_unit
#print axioms tag_count
#print axioms tag_bound
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

