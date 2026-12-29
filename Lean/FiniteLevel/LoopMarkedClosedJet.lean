import LoopMarkedWordRow

/-!
# Actual mixed series on the clipped box for every chart reading of a closed word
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

include mv W src hrd hb f

theorem closed_jet (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    piece s ε 0 (subst F L) 1 X = 0 ∧
      piece s ε 0 (subst F L) 2 X = -(Colour.lie (ε • loopRow W C X)).det / 2 := by
  obtain ⟨he,hd,_⟩ := physical_disc src
  refine Ray.read_trace s ε 0 _ X (by intro i; simp) (high_unit src X hX) hX
    (F:=fun Y => C.hol (displaced W ε Y)) ?_ ((loop_jet mv W C).jet X)
  intro Y hY
  have k := hrd.split he hd f C.gauge (u:=0) (by simpa using hb.le) W hY
  rw [show C.value (E.center (expPoint t 0)) = 1 by rw [exp_zero,center_one,C.unit]] at k
  simpa only [Complex.ofReal_zero,Pi.zero_apply,Contour.value] using! k

theorem closed_approx {n : ℕ} (A : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : Modes l M → ℂ) :
    approx A (subst F L) s ε δ 0 O =
      -(((ε^2) * factor (δ/ε) * (3*pairing (loopRow W C) (loopRow W C)) : ℝ) : ℂ) / 2 := by
  have h := div_pos (physical_disc src).2.1 (physical_disc src).1
  rw [← determinant _ (loop_jet mv W C).turns h]
  rw [← integral_neg,← integral_div]
  apply integral_congr_ae
  filter_upwards [(Gibbs.cube (I:=Free l M) (volume : Measure T) h).full] with X hx
  obtain ⟨k,j⟩ := closed_jet mv W src hrd hb f X hx
  simp [k,j]

#print axioms closed_jet
#print axioms closed_approx
end YMCS.Torus.WilsonLoop.Marked.Ball

