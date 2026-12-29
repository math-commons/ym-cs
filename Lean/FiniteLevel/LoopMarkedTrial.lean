import LoopMarkedUniform

/-!
# Signed impulse at a general bounded scalar probe with no term of degree one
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

structure ScalarTest (s : Scale l m H) (ε δ : ℝ) (U : TwoFields.Mixed l M (AngleSlot M))
    (φ J : Modes l M → ℂ) : Prop where
  bounded : ∀ X, ‖φ X‖ ≤ 2
  cont : Continuous φ
  on_box : ∀ X ∈ Gibbs.box (Free l M) (δ/ε),
    BoundMarks.value s ε X 0 U = φ X ∧ piece s ε 0 U 1 X = 0 ∧ piece s ε 0 U 2 X = J X

variable (test : ScalarTest s ε δ U φ J)
include test

lemma ScalarTest.tilt (a : 0 < δ/ε) (z : ℝ) (D : Modes l M → ℂ) :
    partition (δ/ε) (twist D (fun X => BoundMarks.value s ε X 0 (z • U)) 1) =
      transfer (δ/ε) D φ z := by
  refine integral_congr_ae ((Gibbs.cube (I:=Free l M) (volume : Measure T) a).full.mono ?_)
  intro X hX
  rw [twist,twist,one_mul,← (test.on_box X hX).1]
  congr 2
  rw [BoundMarks.value,BoundMarks.value,← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [AbsoluteSeries.scale,Complex.real_smul,mul_left_comm]

lemma ScalarTest.approx (a : 0 < δ/ε) (z : ℝ) :
    Marked.approx P (z • U) s ε δ 0 (O 0) = (z:ℂ) * partition (δ/ε) J := by
  unfold Marked.approx partition
  rw [← integral_const_mul]
  refine integral_congr_ae ((Gibbs.cube (I:=Free l M) (volume : Measure T) a).full.mono ?_)
  intro X hX
  obtain ⟨_,u,v⟩ := test.on_box X hX
  simp [piece_scale,u,v]

def bill (s : Scale l m H) (hσ : 0 ≤ σ) (o : Site (fine l M))
    (U : TwoFields.Mixed l M (AngleSlot M)) :=
  2*Real.exp 8*cost (joint (TwoFields.corners l M) hσ o) U / quota s

include W hb rt ok in
theorem ScalarTest.finite (first : ExactFirst s E t b ε δ G O)
    (z : ℝ) (hz : |z| * bill s hσ o U ≤ 1) :
    let D := biased s P E t G ε δ 0 W
    partition (δ/ε) D ≠ 0 ∧
    ‖logTilt (δ/ε) D φ z - z * partition (δ/ε) J‖ ≤
      |z| * (bill s hσ o U * (High.expense δ 4 * ε^4)) := by
  let p := TwoFields.corners l M
  have e : 2*Real.exp 8*cost (joint p hσ o) (z • U) / quota s =
      |z| * bill s hσ o U := by
    unfold bill
    rw [scaleCost]
    unfold p
    ring
  obtain ⟨Y,h,k⟩ := cross_reserved p (Function.Embedding.refl _) (fun _ => rfl)
    rt hσ P q (z • U) o first ok (e.trans_le hz)
  rw [e,mul_assoc] at h
  have u : disk (0:AngleSlot M → ℂ) := by intro i; simp
  obtain ⟨nz,_,read⟩ := k 0 u 0 (by simpa using hb.le) (by intro; simp) W
  have d := div_pos (physical_disc first.source).2.1 (physical_disc first.source).1
  have eq : (0:AngleSlot M → ℂ) ∘ (Function.Embedding.refl _) = 0 := rfl
  rw [test.tilt d,eq,test.approx P O d] at read
  refine ⟨nz,?_⟩
  rw [logTilt,← read,add_sub_cancel_left]
  exact (contract (character 0 u) Y).trans ((boundNorm _ _).trans h)

include W hb rt ok src in
theorem ScalarTest.mean :
    let D := biased s P E t G ε δ 0 W
    partition (δ/ε) D ≠ 0 ∧
    ‖response (δ/ε) D φ - partition (δ/ε) J‖ ≤
      bill s hσ o U * (High.expense δ 4 * ε^4) := by
  obtain ⟨O₁,p⟩ := choose_first src
  have k := test.finite W hb P O₁ hσ rt q o ok p
  have z := (k 0 (by simp)).1
  exact ⟨z,from_log z test.cont test.bounded
    (q:=bill s hσ o U) (fun y h => (k y h).2)⟩

#print axioms ScalarTest.tilt
#print axioms ScalarTest.approx
#print axioms ScalarTest.finite
#print axioms ScalarTest.mean
end YMCS.Torus.WilsonLoop.Marked.Ball

