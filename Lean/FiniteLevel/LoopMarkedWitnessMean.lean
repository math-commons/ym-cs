import LoopMarkedWitnessTrim
import LoopMarkedWitnessTest

/-!
# Actual signed response at all accepted low assignments in a single anchored series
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


lemma response_ae {f D₁ D₂ : (ι → T) → ℂ} (a : D₁ =ᵐ[product ι r] D₂) :
    response r D₁ f = response r D₂ f := by
  have u := integral_congr_ae a
  refine integral_congr_ae (a.mono ?_)
  intro X hX
  change TiltProduct.law (product ι r) D₁ X * _ = TiltProduct.law (product ι r) D₂ X * _
  rw [TiltProduct.law,TiltProduct.law,hX,u]

include src rt same₀ a₀ in
theorem witness_mean [Countable J] (U : TwoFields.Mixed l M J) (odd : Odd (d+1)) :
    ∃ Y : Series J,
      cost (outgoing p hσ o) Y ≤ 2*Real.exp 8*cost (joint p hσ o) U / quota s *
        (High.expense δ (d+2) * ε^(d+2)) ∧
      Sees s E e t b G ε δ A₁ U d Y := by
  let e₀ := e.trans (includeLow J Unit)
  have k (i) : incident (newPlace p o) (fun j => taggedOnly (A₁ j)) q hσ i ≤ quota s/2 :=
    (witness_incident hσ q o p A₁ i).trans (a₀ i)
  obtain ⟨Z,z,y⟩ := uniform_mean src hσ rt q o (selected J) e₀
    (by intro i; exact id) (newPlace p o) same₀ k (witness U) odd
  refine ⟨stripped Z,(strip_price hσ o p Z).trans (z.trans ?_),?_⟩
  · obtain ⟨p₀,r₀,_⟩ := physical_disc src
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (witness_price hσ o p U) (by positivity))
        (zero_le_one.trans quota_one))
      (mul_nonneg (expense_nn r₀ _) (by positivity))
  intro w hw u hu v₀ K₁ F₁ J₁ t₁
  obtain ⟨nz,u₀⟩ := y _ (extend_one_disk w hw) u hu v₀ K₁ F₁ J₁ (t₁.gate src w hw A₁)
  have eq := witness_ae src w hw K₁ A₁
  have n₀ : partition (δ/ε) (biased s (fun j => taggedOnly (A₁ j)) E t G ε δ (extendOne w) K₁) =
      partition (δ/ε) (biased s A₁ E t G ε δ w K₁) := integral_congr_ae eq
  rw [n₀] at nz
  refine ⟨nz,?_⟩
  rw [strip_read w hw Z,u₀,response_ae eq]

#print axioms response_ae
#print axioms witness_mean
end YMCS.Torus.WilsonLoop.Marked.Ball
