import LoopMarkedCoverMatchSolo
/-!
# Canonical normalization by the product of the two single-loop factors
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
    (id₁ : (C.combine D).rule.fn 1 = 1)
    {a₀ : ℝ} (p : Control (C.combine D) π₁ e₂ w w₁ a₀) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b)

def jointRatio (v : AngleSlot M → ℝ) :=
  (Real.exp (selfRate C π₁) : ℂ) * (Real.exp (selfRate D π₁) : ℂ) *
  rawRatio (C.combine D) π₁ v

include p z id₁ aa ab d₀ wt in
theorem Control.dual :
    ‖jointRatio C π₁ D v - 1‖ ≤ Real.exp (ceiling (n+o) i d s δ w₁ β₀ a₀ ‖v‖) - 1 := by
  obtain ⟨P,y⟩ := aa
  obtain ⟨Q,z₁⟩ := ab
  obtain ⟨_,_,_,_,R,_,r,t⟩ := p
  have q := (t v z).2
  rw [id₁,split_rate C π₁ D y z₁ (show Realized (C.combine D) π₁ R from ⟨_,r.1⟩) d₀ w wt,Real.exp_add,Complex.ofReal_mul] at q
  exact q

#print axioms jointRatio
#print axioms Control.dual
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

