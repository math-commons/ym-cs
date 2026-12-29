import LoopMarkedRaise
import LoopMarkedWallReadback

/-!
# Cost hypotheses and the joint input triple for the deterministic representative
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


structure StableWindow (s : Scale l m H) (hσ : 0 ≤ σ)
    (P₀ : Potential l M) (D₀ : AnglesAt l M) (a t ρ ξ : ℝ) : Prop where
  pos : 0 < t
  low : t ≤ a
  room : scaleHigh s / ρ ≤ a/2
  high : 4*(scaleHigh s/ρ)/(a*t) ≤ ξ
  small : ξ ≤ 1/4
  gauge : ∀ x i,
    cost (Chart.weight (mul_nonneg zero_le_two hσ) x)
      ((t/2) • asSeries M (P₀ x i)) ≤ a/2
  regular : ∀ j : AngleSlot (fine l M), cost (Chart.weight (mul_nonneg zero_le_two hσ) j.1.1) (D₀ j) ≤ 1/4

def feedRows (s : Scale l m H) (P₀ : Potential l M) (D₀ : AnglesAt l M)
    (t ρ : ℝ) (L : JointLift l M) (e₀ : Edge l M) : Smoothing.Index → mixed l M :=
  Chart.triple
    (fun i => raised l ((t/2) • asSeries M (P₀ e₀.1 i)))
    (fun i => raised l ((t/2) • D₀ (e₀,i)))
    (fun i => (scaleHigh s/ρ) • L (e₀,i))

def switchedRows (s : Scale l m H) (P₀ : Potential l M) (D₀ : AnglesAt l M)
    (t ρ a : ℝ) (L : JointLift l M) (A₁ : Axis → Series Smoothing.Index) : JointLift l M :=
  fun j => raised l (D₀ j) + correction t a A₁
    (feedRows s P₀ D₀ t ρ L j.1) (feedRows s P₀ D₀ t ρ 0 j.1) j.2

variable (v₀ : StableWindow s hσ P₀ D₀ a t ρ ξ)

include v₀

lemma StableWindow.center (j : AngleSlot (fine l M)) :
    cost (site hσ j.1.1) (raised l (D₀ j)) ≤ 1/4 :=
  (raise_cost hσ j.1.1 _).trans (v₀.regular j)

lemma StableWindow.middle (j : AngleSlot (fine l M)) :
    cost (site hσ j.1.1) (raised l ((t/2) • D₀ j)) ≤ a/2 := by
  refine (raise_cost hσ _ _).trans ?_
  rw [scaleCost,abs_of_pos (half_pos v₀.pos)]
  refine (mul_le_of_le_one_right (half_pos v₀.pos).le
    ((v₀.regular j).trans (by norm_num))).trans ?_
  exact div_le_div_of_nonneg_right v₀.low zero_le_two

lemma StableWindow.off (e₀ : Edge l M) (i : Smoothing.Index) :
    cost (site hσ e₀.1) (feedRows s P₀ D₀ t ρ 0 e₀ i) ≤ a/2 := by
  rw [feedRows,Chart.triple]
  split
  · exact (raise_cost hσ e₀.1 _).trans (v₀.gauge e₀.1 i.2)
  split
  · exact v₀.middle hσ (e₀,i.2)
  simpa only [Pi.zero_apply,smul_zero,zeroCost] using (half_pos (v₀.pos.trans_le v₀.low)).le

#print axioms StableWindow.center
#print axioms StableWindow.middle
#print axioms StableWindow.off
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
