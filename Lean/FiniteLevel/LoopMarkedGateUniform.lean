import LoopMarkedGatePacket
import LoopMarkedGateScale

/-!
# One anchored error series represents the actual signed mean on every physical chart point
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


def ReadsMean (s : Scale l m H) (E : Branch l M β τ A) (e : AngleSlot M ↪ J)
    (t b : ℝ) (G : Field (fine l M) → ℂ) (ε δ : ℝ)
    (A₁ : Fin n → TwoFields.Mixed l M J) (U : TwoFields.Mixed l M J)
    (d : ℕ) (R₀ : J → Prop) (Y : Series J) : Prop :=
  ∀ x : J → ℂ, disk x → ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → (∀ i, x (e i) = v i) →
    ∀ B : CoreForm E t v, ∀ φ ψ₀ : Modes l M → ℂ,
    GateTest s ε δ R₀ x A₁ U φ ψ₀ d →
      let D := biased s A₁ E t G ε δ x B
      partition (δ/ε) D ≠ 0 ∧
      ev x Y = response (δ/ε) D φ - partition (δ/ε) ψ₀

include clear same₀ src rt a₀ in
theorem uniform_mean [Countable J] (U : TwoFields.Mixed l M J) (odd : Odd (d+1)) :
    ∃ Y : Series J,
      cost (outgoing p hσ o) Y ≤ 2*Real.exp 8*cost (joint p hσ o) U / quota s *
        (High.expense δ (d+2) * ε^(d+2)) ∧
      ReadsMean s E e t b G ε δ A₁ U d R₀ Y := by
  obtain ⟨k,hk,k₁,step⟩ := scale_into (joint p hσ o) U s
  obtain ⟨Z,budget,read⟩ := leading_reserved p e same₀ rt hσ A₁ q (k • U) o odd src a₀ step
  refine ⟨k⁻¹ • singleHit R₀ Z,?_,?_⟩
  · rw [scaleCost,abs_of_pos (inv_pos.mpr hk),inv_mul_le_iff₀ hk]
    rw [scaleCost,abs_of_pos hk] at budget
    exact (hit_budget R₀ Z _).trans (budget.trans (le_of_eq (by ring)))
  intro y hy w hw m₀ B₀ F₀ H₀ test
  obtain ⟨z,v₀⟩ := (test.scale R₀ y k hk k₁).response src R₀ y hy Z B₀ hw e m₀ clear read
  refine ⟨z,?_⟩
  rw [ev_real,v₀,response_real,partition_real,← mul_sub,Complex.ofReal_inv,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hk.ne')]

#print axioms uniform_mean
end YMCS.Torus.WilsonLoop.Marked.Ball
