import LoopMarkedOnFiber

/-!
# The centered Wilson probe keeps its quadratic chart saving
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

def centeredWord (C : Contour N) (Y : Field N) := C.value Y - 1

def series (t : ℝ) (C : Contour N) := contourSeries t C - 1

def charge (t : ℝ) (C : Contour N) := (Real.exp (2*t*C.word.length) - 1)^2

lemma series_read (t b : ℝ) (C : Contour N) : FieldSeries t b (centeredWord C) (series t C) := by
  intro v h hv
  rw [series,map_sub,map_one,contour_read t b C v h hv,centeredWord]

lemma series_price (C : Contour N) (ht : 0 ≤ t) : ‖series t C‖ ≤ charge t C := by
  rw [series,contourSeries,sub_right_comm,sub_self,zero_sub,norm_neg]
  refine quadratic_bound ?_
  intro i j
  exact (op_entry _ _ _).trans (word_price ht C.point C.word)

lemma centered_bound (C : Contour N) (Y : Field N) : ‖centeredWord C Y‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  linarith [C.bound Y]

lemma centered_gauge (C : Contour N) (g : Frames N) (Y : Field N) :
    centeredWord C (rotate g Y) = centeredWord C Y := by
  rw [centeredWord,centeredWord,C.gauge]

lemma centered_cont (C : Contour N) : Continuous (centeredWord C) := C.continuous.sub continuous_const

lemma centered_origin (C : Contour N) : centeredWord C 1 = 0 := by
  simp [centeredWord,C.unit]

def secondDraw (W : CoreForm E t 0) (C : Contour (fine l M))
    (ε : ℝ) (X : Modes l M) := -(Colour.lie (ε • loopRow W C X)).det / 2

include mv W

lemma centered_limit (C : Contour (fine l M)) (X : Modes l M) :
    Tendsto (fun z : ℝ => centeredWord C (displaced W ε (z • X)) / (z:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (secondDraw W C ε X)) :=
  Ray.second (g:=fun z => C.hol (displaced W ε (z • X))) ((loop_jet mv W C).jet X)

include src hrd hb in
theorem centered_test (C : Contour (fine l M)) :
    ScalarTest s ε δ (subst (series t C) L) (delta W C ε) (secondDraw W C ε) :=
  on_fiber W src hrd hb (series_read t b C) (centered_gauge C) (centered_origin C)
    (centered_bound C) (centered_cont C) (centered_limit mv W C)

include src in
lemma centered_integral (C : Contour (fine l M)) :
    partition (δ/ε) (secondDraw W C ε) = quadratic W C ε δ := by
  have h := div_pos (physical_disc src).2.1 (physical_disc src).1
  unfold partition secondDraw quadratic
  rw [← determinant _ (loop_jet mv W C).turns h,← integral_neg,← integral_div]
  rfl

#print axioms series_read
#print axioms series_price
#print axioms centered_limit
#print axioms centered_test
#print axioms centered_integral
end YMCS.Torus.WilsonLoop.Marked.Ball

