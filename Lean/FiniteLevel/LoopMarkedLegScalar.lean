import LoopMarkedLegTest

/-!
# The full open singleton is scalar in a conjugation-invariant physical packet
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

namespace Leg
open scoped Matrix.Norms.Operator
variable (D V : Leg (fine l M))
variable (i j a c : Color)


def centerMatrix (ε : ℝ) (X : Modes l M) := D.leg (displaced W ε X)

lemma moving_cont (ε : ℝ) : Continuous (displaced W ε) := by
  apply continuous_pi
  intro e
  simp_rw [link_value]
  exact Angular.cont_move.comp ((edgeRow W e).continuous_of_finiteDimensional.const_smul ε)

lemma signed_trace {U : Modes l M → ℂ} (nz : partition r U ≠ 0) :
    (average r U (D.centerMatrix W ε)).trace / 2 = response r U (D.traceProbe W ε) := by
  have hd : Integrable U (product (Free l M) r) := by
    by_contra bad
    exact nz (integral_undef bad)
  have hv : Integrable (TiltProduct.law (product (Free l M) r) U) (product (Free l M) r) :=
    hd.div_const _
  have h (i : Color) : Integrable
      (fun X => TiltProduct.law (product (Free l M) r) U X * D.centerMatrix W ε X i i)
      (product (Free l M) r) :=
    hv.mul_bdd (((D.element_cont i i).comp (moving_cont W ε)).aestronglyMeasurable)
      (Eventually.of_forall fun X => D.element_bound i i _)
  rw [Matrix.trace_fin_two]
  change ((∫ X, TiltProduct.law (product (Free l M) r) U X * D.centerMatrix W ε X 0 0
      ∂product (Free l M) r) + (∫ X, TiltProduct.law (product (Free l M) r) U X *
       D.centerMatrix W ε X 1 1 ∂product (Free l M) r)) / 2 = _
  rw [← integral_add (h 0) (h 1),← integral_div,response]
  apply integral_congr_ae
  filter_upwards with X
  change (_ + _) / 2 = TiltProduct.law (product (Free l M) r) U X * _
  simp only [centerMatrix,leg,Matrix.sub_apply,Matrix.one_apply_eq,traceProbe,centered,
    Matrix.trace_fin_two]
  ring

include mv W src hb adm

theorem singleton :
    let U := signedPacket W G ε (δ/ε)
    ∃ z : ℂ, average (δ/ε) U (D.centerMatrix W ε) = z • (1:Block) ∧
      ‖z - D.traceLead W ε δ‖ ≤ fee s δ * (D.price (rawRadius s δ))^2 * ε^4 := by
  obtain ⟨nz,h⟩ := trace_price mv W src hb D
  refine ⟨_,?_,h⟩
  rw [← signed_trace W D nz]
  exact path_scalar mv adm src W D.base D.path

#print axioms moving_cont
#print axioms signed_trace
#print axioms singleton
end Leg
end YMCS.Torus.WilsonLoop.Marked.Ball
