import LoopMarkedCoverMatchPositive
/-!
# Canonical single-contour amplitude controlled on the entire angular patch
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

variable {μ κ a₀ η : ℝ} {ub : Fin n → Axis}
    (a : Ready s δ β) (g : 0 ≤ w₁)
    (po : 0 < b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (geo : Geometry C w μ κ π₁ a₀) (rp : Room s δ w₁ β d μ κ B₀ i)
    (out : Panel.Output C π₁ e w₁)
    (p : Control C π₁ e w w₁ a₀) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b)
    (id₁ : C.rule.fn 1 = 1)

def rawRatio (v : AngleSlot M → ℝ) :=
  let _rootPlan := π₁
  U (C.mark (Laws.start N β₀ k).a) (expPoint t v) / J (expPoint t v)

def adjusted (v : AngleSlot M → ℝ) := (Real.exp (selfRate C π₁) : ℂ) * rawRatio C π₁ v

include p in
lemma Control.realized : ∃ P, Realized C π₁ P := by
  obtain ⟨_,_,_,_,P,_,r,_⟩ := p
  exact ⟨P,w₁,r.1⟩

include p z id₁ in
theorem Control.solo (d₀ : 0 < δ) (h : ∀ j k, (w j k).claimed) :
    ‖adjusted C π₁ v - 1‖ ≤ Real.exp (ceiling n i d s δ w₁ β₀ a₀ ‖v‖) - 1 := by
  obtain ⟨_,_,_,_,R,_,r,t⟩ := p
  have y (x : Fin i) : total C.rule w (R x) = ∑ j, ∑ k, R x j k := by
    simp [by_rows C w,h]
  have q := (t v z).2
  rw [id₁] at q
  rw [adjusted,self_eq _ _ (P:=R) ⟨_,r.1⟩ d₀]
  simp_rw [PairSum.rate,y] at q
  exact q

#print axioms Control.realized
#print axioms Control.solo
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

