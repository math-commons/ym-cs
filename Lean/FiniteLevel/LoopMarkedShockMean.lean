import LoopMarkedObserved

/-!
# Uniform formula for a radial analytic observable of the complete original shock field
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {J : Type} {U : TwoFields.Mixed l M J} {φ ψ₀ : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

variable (R₀ : J → Prop) (x : J → ℂ) (hx : disk x) (Y : Series J)

variable {d : ℕ} {A₁ : Fin n → TwoFields.Mixed l M J}
    {v : AngleSlot M → ℝ} (B : CoreForm E t v) (hv : ‖v‖ ≤ b)
    (e : AngleSlot M ↪ J) (he : ∀ i, x (e i) = v i) (clear : ∀ i, ¬ R₀ (e i))

variable (p : J → Point (fine l M) 1) (same₀ : ∀ i, p (e i) = TwoFields.corners l M i)
    (a₀ : ∀ i, incident p A₁ q hσ i ≤ quota s / 2)
open YMCS.RowSubstitution

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {ρ : ℝ} (d₀ : Original s E t b ρ hσ L)
   (read : FieldSeries (rawRadius s ρ) 1 ψ F)


include src rt same₀ a₀ d₀ read in
theorem Original.mean [Countable J] (odd : Odd (d+1)) (base : ψ 1 = 0)
    (bounded : ∀ Y, ‖ψ Y‖ ≤ 2) (cont : Continuous ψ) :
    ∃ Y : Series J,
      cost (outgoing p hσ o) Y ≤ allowance hσ (locate ∘ AnalyticHistory.tail) F o s *
        (High.expense δ (d+2) * ε^(d+2)) ∧
      ∀ x : J → ℂ, disk x → ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → (∀ i, x (e i) = v i) →
      ∀ B : CoreForm E t v, ∀ ψ₀ : Modes l M → ℂ,
        (∀ X : Modes l M, Tendsto (fun z : ℝ =>
          ψ (shock B ε (z • X)) / (z:ℂ)^d) (𝓝[≠] 0) (𝓝 (ψ₀ X))) →
        let D := biased s A₁ E t G ε δ x B
        partition (δ/ε) D ≠ 0 ∧
        ev x Y = response (δ/ε) D (fun X => ψ (shock B ε X)) -
          partition (δ/ε) ψ₀ := by
  obtain ⟨Y,c,y⟩ := direct_mean src hσ rt q o e p same₀ a₀ _ _
    (d₀.enlarged hσ e p same₀) F odd
  refine ⟨Y,c,?_⟩
  intro x₀ hx₀ v₀ hv₀ k₀ B₀ f₀ h₀
  exact y x₀ hx₀ v₀ hv₀ k₀ B₀ _ _ (d₀.observe src hσ x₀ hx₀ B₀ hv₀ e k₀ p same₀
    read base bounded cont h₀)

#print axioms Original.mean
end YMCS.Torus.WilsonLoop.Marked.Ball
