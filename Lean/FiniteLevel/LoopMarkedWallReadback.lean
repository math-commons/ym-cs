import LoopMarkedWallRead

/-!
# Exact angular correction for the desired rotated link
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Stable
open YMCS.Triple YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Germ
open scoped ContDiff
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

open YMCS.Descent YMCS.Descent.Chart YMCS.Descent.Stokes YMCS.Descent.First
open ScoreRows.Propagation.Assembly.Smoothing
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible.LocalLift

open Assembly.Smoothing.MatrixData
variable {P₀ : Potential l M} {D₀ : AnglesAt l M}
  (f₀ : Chart.Follows E₀ P₀ (t/2) D₀)

variable {a ξ : ℝ} {A₁ : Axis → Series Smoothing.Index}
  (w₀ : WallDisk a A₁)
  (P₁ : J → Point (fine l M) 1) (u₀ : 0 ≤ ξ)
  {S₁ S₂ : Smoothing.Index → Series J}


lemma wall_turn (g y z : Angular.R) :
    wall (Chart.triple g y z) = ScoreRows.link g * Angular.put z * (ScoreRows.link g)⁻¹ *
      Angular.put y := rfl

include w₀ hx in
theorem correction_read
    (s₁ : ∀ i, cost (w P₁ hσ {locate o}) (S₁ i) ≤ a/2)
    (s₂ : ∀ i, cost (w P₁ hσ {locate o}) (S₂ i) ≤ a/2)
    (g y z : Angular.R)
    (r₁ : ∀ i, ev x (S₁ i) = ((Chart.triple g y z i : ℝ) : ℂ))
    (r₂ : ∀ i, ev x (S₂ i) = ((Chart.triple g y 0 i : ℝ) : ℂ))
    (t : ℝ) :
    let α := Angular.angle (wall (Chart.triple g y z))
    Angular.put α = ScoreRows.link g * Angular.put z * (ScoreRows.link g)⁻¹ * Angular.put y ∧
      ∀ i, ev x (correction t a A₁ S₁ S₂ i) =
        (((t/2)⁻¹ * (α i - y i) : ℝ) : ℂ) := by
  obtain ⟨u,k⟩ := wall_eval hσ o x hx w₀ P₁ s₁ (Chart.triple g y z) r₁
  obtain ⟨v,p⟩ := wall_eval hσ o x hx w₀ P₁ s₂ (Chart.triple g y 0) r₂
  have e := (w₀.back _ v).2
  rw [part1] at e
  refine ⟨(w₀.back _ u).1.trans (wall_turn _ _ _),?_⟩
  intro i
  have sub (A B : Series J) : ev x (A-B) = ev x A - ev x B := by
    rw [ev_eq _ hx,ev_eq _ hx,ev_eq _ hx,map_sub]
  rw [correction,ev_real,sub,k,p,wallEntry,wallEntry,wall_frozen,e,
    Complex.ofReal_mul,Complex.ofReal_sub]

#print axioms wall_turn
#print axioms correction_read
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
