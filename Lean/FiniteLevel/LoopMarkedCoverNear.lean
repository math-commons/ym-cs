import LoopMarkedCoverRadius
/-!
# Signed closeness at terminal radius η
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
    (small : 3 * rowFee s δ β₀ w₁ / 2 ≤ 1)
    (f : Panel.history C π₁ e w₁ V T K₁ X)

variable {b₀ c₀ η : ℝ} (po : 0 < b) (vl : ‖v‖ ≤ η)
    (cap : 2*(η * last d l w₁ i + coefficient d*b₀) ≤ Real.log d.val)
    (rows : ∀ x, timeHalo C.rule R w x ≤ b₀)
    (r₀ : crossSum C.rule R w ≤ c₀)
    (lrg : 0 ≤ rowFee s δ β₀ w₁)

include po vl f y u z hb small g lrg cap rows r₀ in
theorem patch_radial :
    ‖(Real.exp (PairSum.rate C.rule R w) : ℂ) *
      (U (C.mark (Laws.start N β₀ k).a) (expPoint t v) / J (expPoint t v)) - C.rule.fn 1‖ ≤
    Real.exp (majorizer n d (η * last d l w₁ i) (rowFee s δ β₀ w₁) b₀ c₀ +
      (r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁)) - 1 := by
  have nn : 0 ≤ last d l w₁ i := mul_nonneg (charge_nn d) (by unfold reduced; positivity)
  have ff (x : Fin n) :
      (filler e x (Ink.observed V (expPoint t v))).cost ≤ η * last d l w₁ i :=
    (filler_radial C π₁ e f.2.1 po u v z x).trans (mul_le_mul_of_nonneg_right vl nn)
  have a := deviation C π₁ e y u v z hb w
    (fun x => (scalar_toll e _ C.rule R w x ff rows).trans cap) small f
  have p₀ := mul_nonneg ((norm_nonneg _).trans vl) nn
  have b := scalar_debt e _ C.rule R w lrg p₀ ff (y.rows C π₁ e) rows r₀
  exact a.trans (sub_le_sub (Real.exp_le_exp.mpr (add_le_add b le_rfl)) le_rfl)

#print axioms patch_radial
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

