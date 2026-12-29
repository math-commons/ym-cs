import LoopMarkedCoverSeparated
/-!
# Only geometric hypotheses remain on the parent sites of the plan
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

variable (w : ∀ j k : Fin n, Choice C.rule j k)
    {μ κ a₀ : ℝ} {ub : Fin n → Axis}
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (y₀ : 0 ≤ rowFee s δ β₀ w₁)

def Geometry (μ κ : ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U → ℝ → Prop
  | _,_,_,_,_, .start _,_ => True
  | _,_,_,_,_, .next old ..,a =>
    Geometry μ κ old (a+1) ∧
    Spread C.rule w (Panel.sites C old) σ μ κ ∧
    Far C.rule w (Panel.sites C old) σ a

def constant (l : ℕ+) (μ κ B₀ : ℝ) :=
  1+Real.exp κ*(3*B₀*|siteFee l μ|)

include b₀ in
lemma constant_ge (l : ℕ+) (μ κ : ℝ) : 1 ≤ constant l μ κ B₀ := by
  unfold constant
  exact le_add_of_nonneg_right (by positivity)

include b₀ in
lemma constant_nn (l : ℕ+) (μ κ : ℝ) : 0 ≤ constant l μ κ B₀ :=
  zero_le_one.trans (constant_ge b₀ l μ κ)

theorem discount_next (a : ℝ) : 2*Real.exp (-(a+1)) ≤ Real.exp (-a) := by
  have x : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right x (Real.exp_pos _).le).trans ?_
  exact le_of_eq (by rw [← Real.exp_add]; congr 1; ring)

#print axioms Geometry
#print axioms constant_ge
#print axioms constant_nn
#print axioms discount_next
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

