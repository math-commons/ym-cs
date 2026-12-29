import LoopMarkedRawCost

/-!
# The new high rows evaluate to the actual displaced links without a change of gauge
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
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}


lemma raw_exp (s : Scale l m H) (a : 0 < δ) (X : Modes l M) :
    expPoint (rawRadius s δ) (rawPoint W s δ ε X) = displaced W ε X := by
  have p := positive_high s
  funext e
  rw [link_value]
  change Colour.move (WithLp.toLp 2
    (fun i => rawRadius s δ / 2 * rawPoint W s δ ε X (e,i))) = _
  congr 1
  ext i
  change rawRadius s δ / 2 * (δ * (ε/scaleHigh s) * edgeRow W e X i) =
    ε * edgeRow W e X i
  rw [rawRadius]
  field_simp

lemma raw_zero (s : Scale l m H) :
    rawPoint W s δ ε 0 = 0 := by ext; simp [rawPoint]

include mv W in
theorem raw_evaluation (X : Modes l M)
    (p : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1) :
    rowAt (rawRow W δ) (highArgument (scaleHigh s) ε X) 0 = rc (rawPoint W s δ ε X) := by
  let v := highArgument (scaleHigh s) ε X
  have h : disk (TwoFields.combined v (0:AngleSlot M → ℂ)) := by
    rintro (a|a)
    · simpa [TwoFields.combined] using p a
    simp [TwoFields.combined]
  funext i
  rw [rowAt,rawRow,ev_eq _ h,map_sum,rc,rawPoint,draw_of_natural _ (edge_jet mv W i.1).turns]
  have a : draw (scalar (rows (edgeRow W i.1))) univ X i.2 =
      ∑ j, scalar (rows (edgeRow W i.1)) j * X j i.2 := by simp [draw]
  rw [a,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [MeanSeries.letter]
  change test (Occurrence.character _ h) (atom _ _) = _
  rw [basis_eval,Occurrence.point]
  simp [v,TwoFields.combined,highArgument]
  ring

#print axioms raw_exp
#print axioms raw_zero
#print axioms raw_evaluation
end YMCS.Torus.WilsonLoop.Marked.Ball
