import LoopMarkedRadiusFreeze
/-!
# The inherited angular gain survives the signed contraction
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
theorem angular_distance :
    ‖(Real.exp (PairSum.rate C.rule R w) : ℂ) *
      (U (C.mark (Laws.start N β₀ k).a) (expPoint t v) / J (expPoint t v)) - C.fn (π₁.back (expPoint t v))‖ ≤
    Real.exp ((later (due e (Ink.observed V (expPoint t v)) C.rule R w)) +
      (r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁*‖v‖)) - 1 := by
  have price : Price e (Ink.observed V (expPoint t v)) C.rule R w :=
    ⟨y.small C π₁ e small,budget⟩
  have a := f.formula C π₁ e w₁ u hb
  have c := resolution e _ C.rule R w price y.2
  have t' := (angular_gain T (f.2.2.1.account.mixed ()).1 v (z.trans hb)).trans
    (mul_le_mul_of_nonneg_right a.2.1 (norm_nonneg v))
  rw [(a.2.2 v z).2,mul_assoc,← NormedSpace.exp_add,← positive_factor e
    (Ink.observed V (expPoint t v)) C.rule R w]
  have h := c.gap _ (seed e _ C.rule R w (Ink.unit_entries V (expPoint t v)))
    ((norm_add_le _ _).trans (add_le_add a.1 t'))
  rw [complete_at,after_sheet] at h
  have data : Ink.observed V (expPoint t v) = C.matrix (π₁.back (expPoint t v)) := by
    funext j
    rw [Ink.observed,f.1 j]
    rfl
  rw [show C.rule.fn (Ink.observed V (expPoint t v)) = C.fn (π₁.back (expPoint t v)) from
    congrArg C.rule.fn data] at h
  exact h



#print axioms angular_distance
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

