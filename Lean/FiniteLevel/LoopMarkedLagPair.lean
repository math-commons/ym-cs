import LoopMarkedLagPrice
/-!
# Joint signed estimates with the single-loop corrections even at coincidence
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
variable (e₂ : Fin r ≃ Fin (4*(n+o)) × Fin d.val)
    (w : ∀ j k, Choice (C.combine D).rule j k)
    (wt : Within (n:=n) (o:=o) w)
    (d₀ : 0 < δ)
    (aa : ∃ P, Realized C π₁ P) (ab : ∃ Q, Realized D π₁ Q)

    (a : Ready s δ β) (g : 0 ≤ w₁) (po : 0 < b) (hb : b ≤ 1)
    {μ κ α : ℝ} {ub : Fin (n+o) → Axis}
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity (C.combine D).origin ub B₀) (b₀ : 0 ≤ B₀)
    {a₀ : ℝ}
    (geo : Geometry (C.combine D) w μ κ π₁ a₀)
    (rp : Room s δ w₁ β d μ κ B₀ i)
    (out : Panel.Output (C.combine D) π₁ e₂ w₁)

def exponent (n : ℕ) (s : Scale l m H) (δ w₁ β₀ β : ℝ) (d : ℕ+)
    (μ κ B₀ r : ℝ) := n/β₀*accuracy s δ w₁ d μ κ B₀ β r

def loss (n : ℕ) (s : Scale l m H) (δ w₁ β₀ : ℝ) (d : ℕ+) :=
  n/β₀ * interaction s δ w₁ d

include wt aa ab a g po hb mu lrg multi b₀ geo rp out in
theorem coarse (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b) :
    J (expPoint t v) ≠ 0 ∧
    ‖jointRatio C π₁ D v‖ ≤
      Real.exp (exponent (n+o) s δ w₁ β₀ β d μ κ B₀ ‖v‖ +
        loss (n+o) s δ w₁ β₀ d * coupon a₀) := by
  obtain ⟨P,s₁⟩ := aa
  obtain ⟨Q,s₂⟩ := ab
  obtain ⟨V,T,K₁,X,f,c⟩ := out
  obtain ⟨R,y⟩ := extract (C.combine D) π₁ e₂ a g f.2.1
  have T₀ := clipped _ π₁ e₂ a g y v z hb w f mu lrg multi b₀ geo po rp
  rw [split_rate C π₁ D s₁ s₂ (show Realized (C.combine D) π₁ R from ⟨_,y.1⟩) a.cut w wt,
    Real.exp_add,Complex.ofReal_mul] at T₀
  refine ⟨(c.2.2 v z).1,?_⟩
  refine (norm_le_norm_sub_add _ ((C.combine D).fn (π₁.back (expPoint t v)))).trans ?_
  exact (add_le_add T₀ ((C.combine D).bound _)).trans (sub_add_cancel _ _).le

#print axioms exponent
#print axioms loss
#print axioms coarse
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

