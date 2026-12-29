import LoopMarkedSignedMean
import LocalPrediction

/-!
# Explicit absolute angle series on every fundamental closed word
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
variable {N : Shape}

def placement (N : Shape) : Placement (AngleSlot N) N := fun e a => (e,a)

def contourSeries (t : ℝ) (C : Contour N) : Series (AngleSlot N) :=
  1 - MeanSeries.quadratic (word (fromAngles
    (fun e => MeanSeries.generator (placement N e) (t/2))) C.point C.word)

lemma contour_read (t b : ℝ) (C : Contour N) :
    FieldSeries t b C.value (contourSeries t C) := by
  intro v _ hv
  have a : expPoint t v = linksOf (angles (placement N) (t/2) v) := rfl
  rw [contourSeries,map_sub,map_one,Contour.value]
  have y := Ray.traced (C.hol (expPoint t v))
  have j := read_quadratic (unitPoint v hv) (g:=C.hol (expPoint t v))
    (B:=word (fromAngles (fun e => MeanSeries.generator (placement N e) (t/2)))
      C.point C.word) (by
      rw [read_word (reads (X:=fun e => MeanSeries.generator (placement N e) (t/2))
        (a:=angles (placement N) (t/2) v) (fun e => gen_eval v hv _ _)),a]
      rfl)
  rw [j]
  linear_combination -y

lemma contour_bound (C : Contour N) (ht : 0 ≤ t) (cap : t ≤ 1/2)
    (small : C.word.length * t ≤ 1/16) :
    ‖contourSeries t C‖ ≤ 1 + (8*C.word.length*t)^2 := by
  have h := angles_near (X:=fun e => MeanSeries.generator (placement N e) (t/2))
    (fun e => gen_bound (placement N e) (by positivity)) (by linarith)
  unfold contourSeries
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_one.le
  refine (quadratic_bound (word_near (by positivity) h _ _ ?_)).trans ?_
  · nlinarith
  apply le_of_eq
  ring

#print axioms contour_read
#print axioms contour_bound
end YMCS.Torus.WilsonLoop.Marked.Ball

