import LoopMarkedFixedChart

/-!
# Putting stationary low rows in the joint metric without a rate loss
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

abbrev mixed (l : ℕ+) (M : Shape) := TwoFields.Mixed l M (AngleSlot M)
def site (hσ : 0 ≤ σ) (x : Site (fine l M)) :=
  joint (TwoFields.corners l M) hσ x


def lowTag (l : ℕ+) (M : Shape) : AngleSlot M ↪ ScoreRows.Letter l M :=
  Function.Embedding.inr

def raised (l : ℕ+) (D : Series (AngleSlot M)) : mixed l M :=
  rename (lowTag l M) D

lemma raise_cost (x₀ : Site (fine l M)) (D : Series (AngleSlot M)) :
    cost (site hσ x₀) (raised l D) ≤ cost (Chart.weight (mul_nonneg zero_le_two hσ) x₀) D := by
  let q₁ := fun j : AngleSlot M => locate (Cells.start l j.1.1)
  have h := rename_price (lowTag l M) D q₁
    (TwoFields.mark (TwoFields.corners l M)) (fun _ => rfl) (angleRate l hσ) {locate x₀}
  refine h.trans ?_
  apply (SpatialCost.converges _ _).tsum_le_tsum _ (SpatialCost.converges _ _)
  intro n
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have d := diam_rescale ({locate x₀} ∪ q₁ '' (n.support : Set (AngleSlot M)))
  rw [Set.image_union,Set.image_singleton,Set.image_image] at d
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left d (mul_nonneg zero_le_two hσ)

lemma raise_eval (D : Series (AngleSlot M)) (y : Slot l M → ℝ) (u : Row M) (hu : Propagation.Box u) :
    ev (TwoFields.combined y (rc u)) (raised l D) = evaluateReal D u := by
  rw [raised,rename_ev,eval_eq _ _ hu]
  rfl

lemma raise_pure (l : ℕ+) (D : Series (AngleSlot M)) :
    TwoFields.strip 0 (raised l D) = 0 := by
  apply Degrees.same
  intro n
  rw [TwoFields.strip_coeff,show AbsoluteSeries.entry n (0:mixed l M) = 0 from map_zero (projection n)]
  by_cases h : n ∈ Set.range (Finsupp.embDomain (lowTag l M))
  · obtain ⟨m,rfl⟩ := h
    have u : TwoFields.high (Finsupp.embDomain (lowTag l M) m) = 0 := by
      ext i
      apply Finsupp.embDomain_notin_range
      rintro ⟨x,hx⟩
      cases hx
    rw [u]
    simp [Degrees.deg,slots]
  simp [raised,rename_none _ D n h]

#print axioms raise_cost
#print axioms raise_eval
#print axioms raise_pure
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
