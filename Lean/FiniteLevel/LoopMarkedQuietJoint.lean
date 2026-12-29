import LoopMarkedQuietRates
/-!
# Identity estimate for the physically normalized pair on one actual plan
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
    (arc : Reach (C.combine D) w σ μ κ) (sep : Distant (C.combine D) w l i σ α)
    (rp : Room s δ w₁ β d μ (offset κ μ σ) B₀ i)
    (p : Control (C.combine D) π₁ e₂ w w₁ (creditAt σ α))

include wt aa ab a g po hb mu lrg multi b₀ arc sep rp p in
theorem Control.cooled_pair (sc : C.rule = Panel.ordinary n) (sd : D.rule = Panel.ordinary o) :
    ‖jointRatio C π₁ D 0 - 1‖ ≤
      (calibrated s δ w₁ d μ (offset κ μ σ) B₀ (creditAt σ α)).value ((n+o:ℕ)/β₀) β⁻¹ := by
  obtain ⟨P,s₁⟩ := aa
  obtain ⟨Q,s₂⟩ := ab
  obtain ⟨_,_,_,_,R,f,y,_⟩ := p
  have combine : (C.combine D).rule = twoTrace n o := by
    change C.rule.combine D.rule = _
    rw [sc,sd]
  have p₀ : Orthogonal (C.combine D).rule w e₂ R := by
    have help {P : Panel.Rule (n+o)} (u : ∀ i j, Choice P i j)
        (v : Within (n:=n) (o:=o) u) (x : P = twoTrace n o) : Orthogonal P u e₂ R := by
      subst P
      exact traces_orthogonal u e₂ R v
    exact help w wt combine
  have u : (C.combine D).rule.fn 1 = 1 := by
    rw [combine]
    change (Matrix.trace (word (1 : Fin n → Block)) / 2) * (Matrix.trace (word (1 : Fin o → Block)) / 2) = 1
    rw [word_one,word_one]
    norm_num [Matrix.trace,Color,Fin.sum_univ_two]
  have t := blank_geometric _ π₁ e₂ a g y hb w f mu lrg multi b₀
    (initial _ π₁ w lrg mu arc sep) po rp p₀
  rw [u,scale_identity π₁ e₂,split_rate C π₁ D s₁ s₂ (show Realized (C.combine D) π₁ R from ⟨_,y.1⟩) a.cut w wt,
    Real.exp_add,Complex.ofReal_mul] at t
  exact t

#print axioms Control.cooled_pair
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

