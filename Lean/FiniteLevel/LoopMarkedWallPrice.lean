import LoopMarkedConjugate

/-!
# Weighted angular cost of switching on the shock variable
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


def normalize (a : ℝ) (X : Smoothing.Index → Series J) :=
  fun i => a⁻¹ • X i

def correction (t a : ℝ) (A₁ : Axis → Series Smoothing.Index)
    (S₁ S₂ : Smoothing.Index → Series J) :=
  fun i => (t/2)⁻¹ • (subst (A₁ i) (normalize a S₁) - subst (A₁ i) (normalize a S₂))

lemma normalized_price (p₁ : 0 < a) (b₁ : Smoothing.Index → Series J)
    (s₁ : ∀ i, cost (w P₁ hσ {locate o}) (b₁ i) ≤ a/2) (i : Smoothing.Index) :
    cost (w P₁ hσ {locate o}) (normalize a b₁ i) ≤ 1/2 := by
  rw [normalize,scaleCost,abs_of_pos (inv_pos.mpr p₁),inv_mul_le_iff₀ p₁]
  exact (s₁ i).trans (le_of_eq (by ring))

include w₀ in
lemma correction_price (ht : 0 < t)
    (s₁ : ∀ i, cost (w P₁ hσ {locate o}) (S₁ i) ≤ a/2)
    (s₂ : ∀ i, cost (w P₁ hσ {locate o}) (S₂ i) ≤ a/2)
    (hd : ∀ i, cost (w P₁ hσ {locate o}) (S₁ i - S₂ i) ≤ ξ)
    (i : Axis) :
    cost (w P₁ hσ {locate o}) (correction t a A₁ S₁ S₂ i) ≤ 4*ξ/(a*t) := by
  have y := w₀.pos
  have k : 0 ≤ ξ := (SpatialCost.nonneg _ _).trans (hd (0,0))
  have v := AbsoluteComposition.variation P₁ hσ {locate o} (fun _ => locate o) (A₁ i)
    (normalize a S₂) (normalize a S₁) (fun _ => rfl) (q:=1/2) (by norm_num)
    (show 0 ≤ a⁻¹*ξ by positivity) (normalized_price hσ o P₁ y _ s₁)
    (fun j => (normalized_price hσ o P₁ y _ s₂ j).trans (by norm_num))
    (fun j => by
      rw [normalize,normalize,← smul_sub,scaleCost,abs_of_pos (inv_pos.mpr y)]
      exact mul_le_mul_of_nonneg_left (hd j) (by positivity))
  rw [correction,scaleCost,abs_of_pos (inv_pos.mpr (half_pos ht)),inv_mul_le_iff₀ (half_pos ht)]
  simp only [Metric.diam_singleton,mul_zero,Real.exp_zero,one_mul] at v
  refine v.trans ((mul_le_of_le_one_left (by positivity : 0 ≤ a⁻¹*ξ/(1-1/2))
    (w₀.price i)).trans ?_)
  exact le_of_eq (by field_simp; ring)

#print axioms normalized_price
#print axioms correction_price
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
