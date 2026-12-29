import LoopMarkedCoverCorrection
/-!
# Uniform closeness to the empty observable on the actual real patch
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

variable {V : Fin n → Chart M t b} {T K₁ : Series (Var M r)}
    {X : Fin r → Series (Fin r)} (a : Ready s δ β) (g : 0 ≤ w₁)
    (h : Panel.path C e w₁ π₁ V T K₁ X)
variable {R : Fin i → MatrixAt n} (y : Exact C π₁ e w₁ X R)
    (u : 0 < i) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (budget : ∀ j, PairSum.toll e (Ink.observed V (expPoint t v)) C.rule R w j ≤ Real.log d.val)
    (small : 3 * rowFee s δ β₀ w₁ / 2 ≤ 1)
    (f : Panel.history C π₁ e w₁ V T K₁ X)

include f y u z hb budget small in
theorem deviation :
    ‖(Real.exp (PairSum.rate C.rule R w) : ℂ) *
      (U (C.mark (Laws.start N β₀ k).a) (expPoint t v) / J (expPoint t v)) - C.rule.fn 1‖ ≤
    Real.exp ((∑ k, due e (Ink.observed V (expPoint t v)) C.rule R w k) +
      (r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁)) - 1 := by
  have price : Price e (Ink.observed V (expPoint t v)) C.rule R w :=
    ⟨y.small C π₁ e small,budget⟩
  have a := f.formula C π₁ e w₁ u hb
  have c := resolution e _ C.rule R w price y.2
  have t' := (freeze_bound _ (rc_unit (unit_box (z.trans hb))) T).trans a.2.1
  rw [(a.2.2 v z).2,mul_assoc,← NormedSpace.exp_add,← positive_factor e
    (Ink.observed V (expPoint t v)) C.rule R w]
  exact c.deviation _ ((norm_add_le _ _).trans (add_le_add a.1 t'))

lemma identity_product (L : List (Contour N)) : (Panel.words L).rule.fn 1 = 1 := by
  induction L with
  | nil => simp [words,Panel.empty,Panel.ordinary,Ink.closure,Color]
  | cons C L ih =>
    change (Panel.ordinary C.word.length).fn 1 * (Panel.words L).rule.fn 1 = 1
    rw [ih,mul_one]
    change Matrix.trace (word (1 : Fin C.word.length → Block)) / 2 = 1
    rw [word_one]
    simp [Color]

#print axioms deviation
#print axioms identity_product
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

