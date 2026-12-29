import LoopMarkedCoverMatchQuotient
/-!
# One shared control for the two solo insertions and the paired measurement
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

variable {o : ℕ} (D : Panel.Family N o)
    {P : Fin i → MatrixAt n} {Q : Fin i → MatrixAt o} {R : Fin i → MatrixAt (n+o)}
variable (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b)
    {a₀ : ℝ} (d₀ : 0 < δ)
    (w : ∀ j k, Choice C.rule j k) (y : ∀ j k, Choice D.rule j k)
    (u : ∀ j k, Choice (C.combine D).rule j k)

def Triplet (d : ℕ+) (w₁ a₀ : ℝ) :=
  (∀ j k, (w j k).claimed) ∧ (∀ j k, (y j k).claimed) ∧ Within (n:=n) (o:=o) u ∧
  Control C π₁ (Panel.repeatCode d _) w w₁ a₀ ∧
  Control D π₁ (Panel.repeatCode d _) y w₁ a₀ ∧
  Control (C.combine D) π₁ (Panel.repeatCode d _) u w₁ a₀

variable (c : C.rule.fn 1 = 1) (f : D.rule.fn 1 = 1)
    (t₀ : Triplet C π₁ D w y u d w₁ a₀)

lemma unit_product (c : C.rule.fn 1 = 1) (f : D.rule.fn 1 = 1) :
    (C.combine D).rule.fn 1 = 1 := by
  change C.rule.fn 1 * D.rule.fn 1 = 1
  rw [c,f,mul_one]

include t₀ c f d₀ z in
theorem Triplet.relative_close
    (a : ceiling n i d s δ w₁ β₀ a₀ ‖v‖ < Real.log 2)
    (g : ceiling o i d s δ w₁ β₀ a₀ ‖v‖ < Real.log 2) :
    ‖relative C π₁ D v - 1‖ ≤ spreadCost (ceiling n i d s δ w₁ β₀ a₀ ‖v‖)
      (ceiling o i d s δ w₁ β₀ a₀ ‖v‖) := by
  obtain ⟨j,k,g₀,A,B,H⟩ := t₀
  have t := Control.dual C π₁ D _ u g₀ d₀ (A.realized C π₁ _ w) (B.realized D π₁ _ y)
    (unit_product C D c f) H v z
  rw [additive] at t
  rw [relative_cancel]
  exact quotient_close (A.solo C π₁ _ w v z c d₀ j) (B.solo D π₁ _ y v z f d₀ k) t a g

#print axioms Triplet
#print axioms Triplet.relative_close
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

