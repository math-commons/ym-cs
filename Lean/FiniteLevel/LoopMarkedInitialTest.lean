import LoopMarkedTrial
import LoopMarkedLeadingExact

/-!
# Direct signed estimates two degrees beyond the first even radial coefficient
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

variable {d : ℕ}

structure InitialTest (s : Scale l m H) (ε δ : ℝ) (U : TwoFields.Mixed l M (AngleSlot M))
    (φ J : Modes l M → ℂ) (d : ℕ) : Prop where
  odd : Odd (d+1)
  below : Below s ε δ 0 d U
  bounded : ∀ X, ‖φ X‖ ≤ 2
  cont : Continuous φ
  on_box : ∀ X ∈ Gibbs.box (Free l M) (δ/ε),
    BoundMarks.value s ε X 0 U = φ X ∧ piece s ε 0 U d X = J X

variable (test : InitialTest s ε δ U φ J d)
include test

lemma InitialTest.tilt (a : 0 < δ/ε) (z : ℝ) (D : Modes l M → ℂ) :
    partition (δ/ε) (twist D (fun X => BoundMarks.value s ε X 0 (z • U)) 1) =
      transfer (δ/ε) D φ z := by
  refine integral_congr_ae ((Gibbs.cube (I:=Free l M) (volume : Measure T) a).full.mono ?_)
  intro X hX
  rw [twist,twist,one_mul,← (test.on_box X hX).1]
  congr 2
  rw [BoundMarks.value,BoundMarks.value,← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [AbsoluteSeries.scale,Complex.real_smul,mul_left_comm]

lemma InitialTest.exact_piece (a : 0 < δ/ε) (z : ℝ) :
    partition (δ/ε) (piece s ε 0 (z • U) d) = (z:ℂ) * partition (δ/ε) J := by
  unfold partition
  rw [← integral_const_mul]
  refine integral_congr_ae ((Gibbs.cube (I:=Free l M) (volume : Measure T) a).full.mono ?_)
  intro X hX
  rw [piece_scale,(test.on_box X hX).2]

include W hb rt ok src in
theorem InitialTest.finite
    (z : ℝ) (hz : |z| * bill s hσ o U ≤ 1) :
    let D := biased s P E t G ε δ 0 W
    partition (δ/ε) D ≠ 0 ∧
    ‖logTilt (δ/ε) D φ z - z * partition (δ/ε) J‖ ≤
      |z| * (bill s hσ o U * (High.expense δ (d+2) * ε^(d+2))) := by
  let p := TwoFields.corners l M
  have e : 2*Real.exp 8*cost (joint p hσ o) (z • U) / quota s =
      |z| * bill s hσ o U := by
    unfold bill
    rw [scaleCost]
    unfold p
    ring
  obtain ⟨Y,h,k⟩ := leading_reserved p (Function.Embedding.refl _) (fun _ => rfl)
    rt hσ P q (z • U) o test.odd src ok (e.trans_le hz)
  rw [e,mul_assoc] at h
  have u : disk (0:AngleSlot M → ℂ) := by intro i; simp
  obtain ⟨nz,_,read⟩ := k 0 u (test.below.scale z) 0 (by simpa using hb.le) (by intro; simp) W
  have a := div_pos (physical_disc src).2.1 (physical_disc src).1
  rw [test.tilt a,test.exact_piece a] at read
  refine ⟨nz,?_⟩
  rw [logTilt,← read,add_sub_cancel_left]
  exact (contract (character 0 u) Y).trans ((boundNorm _ _).trans h)

include W hb rt ok src in
theorem InitialTest.mean :
    let D := biased s P E t G ε δ 0 W
    partition (δ/ε) D ≠ 0 ∧
    ‖response (δ/ε) D φ - partition (δ/ε) J‖ ≤
      bill s hσ o U * (High.expense δ (d+2) * ε^(d+2)) := by
  have k := test.finite W src hb P hσ rt q o ok
  have z := (k 0 (by simp)).1
  exact ⟨z,from_log z test.cont test.bounded
    (q:=bill s hσ o U) (fun y h => (k y h).2)⟩

#print axioms InitialTest.tilt
#print axioms InitialTest.exact_piece
#print axioms InitialTest.finite
#print axioms InitialTest.mean
end YMCS.Torus.WilsonLoop.Marked.Ball

