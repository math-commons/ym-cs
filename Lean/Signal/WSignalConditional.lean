import WSignalBlank
import LoopMarkedLagPrice
/-!
# Second-order exchange for the signed marked integral with actual terminal angles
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

include f po u z

lemma last_background :
    ‖Panel.background e (Ink.observed V (expPoint t v))‖ ≤ n * (‖v‖*last d l w₁ i) := by
  rw [background]
  refine (norm_sum_le _ _).trans ?_
  simpa only [filler,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun j _ => filler_radial C π₁ e f.2.1 po u v z j)

include hb y in
theorem conditional_read :
    ∃ G : Series (Fin r), ‖G‖ ≤ n * (‖v‖*last d l w₁ i) +
      (r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁) ∧
      J (expPoint t v) ≠ 0 ∧ rawRatio C π₁ v = Panel.ruleAt e C.rule 1
        (exp (∑ j, polynomial (Panel.labels e) (R j)) * exp G) := by
  have a := f.formula C π₁ e w₁ u hb
  have j := (freeze_bound _ (rc_unit (unit_box (z.trans hb))) T).trans a.2.1
  let B := Panel.background e (Ink.observed V (expPoint t v))
  let P := frozen 0 K₁ - Ink.assemble X
  refine ⟨B + (P + frozen (rc v) T), (norm_add_le _ _).trans (add_le_add
    (last_background C π₁ e u v z f po) ((norm_add_le _ _).trans (add_le_add a.1 j))),
    (a.2.2 _ z).1,?_⟩
  rw [rawRatio,(a.2.2 _ z).2,← Panel.unpack_all,← y.2,NormedSpace.exp_add,NormedSpace.exp_add]
  dsimp only [B,P]
  congr 1
  ring

#print axioms last_background
#print axioms conditional_read
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
