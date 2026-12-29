import LoopMarkedSlope
import AngularImage

/-!
# Scaling the actual closed-word probe at a fixed low background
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

def delta (W : CoreForm E t 0) (C : Contour (fine l M)) (ε : ℝ) (X : Modes l M) :=
  C.value (displaced W ε X) - 1

def quadratic (W : CoreForm E t 0) (C : Contour (fine l M)) (ε δ : ℝ) :=
  -(((ε^2) * factor (δ/ε) * (3*pairing (loopRow W C) (loopRow W C)) : ℝ) : ℂ) / 2

lemma delta_bound (C : Contour (fine l M)) (X : Modes l M) : ‖delta W C ε X‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  linarith [C.bound (displaced W ε X)]

lemma delta_continuous (C : Contour (fine l M)) : Continuous (delta W C ε) := by
  have h : Continuous (displaced W ε) := by
    apply continuous_pi
    intro e
    simp_rw [link_value]
    exact Angular.cont_move.comp ((edgeRow W e).continuous_of_finiteDimensional.const_smul ε)
  exact (C.continuous.comp h).sub continuous_const

include src hrd hb f W

lemma scaled_twist (z : ℝ) (D : Modes l M → ℂ) :
    partition (δ/ε)
      (twist D (fun X => BoundMarks.value s ε X 0 (z • subst F L)) 1) =
      transfer (δ/ε) D (delta W C ε) z := by
  obtain ⟨he,hd,_⟩ := physical_disc src
  refine integral_congr_ae ((Gibbs.cube (I:=Free l M) (volume : Measure T)
    (div_pos hd he)).full.mono ?_)
  intro X hX
  have k := hrd.split he hd f C.gauge (u:=0) (by simpa using hb.le) W hX
  rw [show C.value (E.center (expPoint t 0)) = 1 by rw [exp_zero,center_one,C.unit]] at k
  have e : BoundMarks.value s ε X 0 (subst F L) = delta W C ε X := by
    simpa only [Complex.ofReal_zero,Pi.zero_apply] using! k
  rw [twist,twist,one_mul,← e]
  congr 2
  rw [BoundMarks.value,BoundMarks.value,← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [AbsoluteSeries.scale,Complex.real_smul,mul_left_comm]

include mv in
lemma scaled_quadratic (z : ℝ) :
    approx P (z • subst F L) s ε δ 0 (O 0) = (z:ℂ) * quadratic W C ε δ := by
  have h := closed_approx mv W src hrd hb f P (O 0)
  unfold quadratic
  rw [← h,approx,approx]
  unfold partition
  rw [← integral_const_mul]
  have d := div_pos (physical_disc src).2.1 (physical_disc src).1
  refine integral_congr_ae ((Gibbs.cube (I:=Free l M) (volume : Measure T) d).full.mono ?_)
  intro X hX
  simp [piece_scale,(closed_jet mv W src hrd hb f X hX).1]

#print axioms delta_bound
#print axioms delta_continuous
#print axioms scaled_twist
#print axioms scaled_quadratic
end YMCS.Torus.WilsonLoop.Marked.Ball

