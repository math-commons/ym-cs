import LoopMarkedLegJet

/-!
# Coefficients of the actual signed physical integral for a singleton and a pair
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


def traceProbe (ε : ℝ) := fun X => D.centered (displaced W ε X)
def pairProbe (ε : ℝ) (i j a c : Color) :=
  fun X => D.element i j (displaced W ε X) * V.element a c (displaced W ε X)

lemma raw_radius (s : Scale l m H) (p : 0 < δ) : 0 ≤ rawRadius s δ :=
  mul_nonneg zero_le_two (div_pos (positive_high s) p).le

lemma double (U : Modes l M → ℂ) :
    response r U (D.pairProbe W V ε i j a c) =
      2 * response r U (fun X => D.pair V i j a c (displaced W ε X)) := by
  rw [response,response,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  unfold pairProbe pair
  ring

include mv W src hb

theorem trace_test :
    InitialTest s ε δ (subst (D.centerSeries (rawRadius s δ)) (rawRow W δ))
      (D.traceProbe W ε) (D.second W ε) 2 :=
  raw_initial mv W src hb (by exact ⟨1,rfl⟩) (D.center_read _)
    D.center_unit D.center_bound D.center_cont (second_limit mv W D)

theorem tensor_test :
    InitialTest s ε δ (subst (D.paired V (rawRadius s δ) i j a c) (rawRow W δ))
      (fun X => D.pair V i j a c (displaced W ε X))
      (fun X => D.tangentAt W ε X i j * V.tangentAt W ε X a c / 2) 2 :=
  raw_initial mv W src hb (by exact ⟨1,rfl⟩) (D.pair_read V _ i j a c)
    (D.pair_unit V i j a c) (D.pair_bound V i j a c) (D.pair_cont V i j a c)
    (pair_limit mv W D V i j a c)

theorem trace_price :
    let U := signedPacket W G ε (δ/ε)
    partition (δ/ε) U ≠ 0 ∧
    ‖response (δ/ε) U (D.traceProbe W ε) - D.traceLead W ε δ‖ ≤
      fee s δ * (D.price (rawRadius s δ))^2 * ε^4 := by
  obtain ⟨z,k⟩ := (trace_test mv W src hb D).original mv W src hb
  obtain ⟨p,d,_⟩ := physical_disc src
  rw [second_mean mv W D (div_pos d p)] at k
  have h := mul_le_mul_of_nonneg_left (D.center_price (raw_radius s d)) (fee_nonneg s d)
  refine ⟨z,k.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (by positivity)))⟩
  unfold fee
  norm_num
  ring

theorem tensor_price :
    let U := signedPacket W G ε (δ/ε)
    partition (δ/ε) U ≠ 0 ∧
    ‖response (δ/ε) U (D.pairProbe W V ε i j a c) - D.tensorLead W V ε δ i j a c‖ ≤
      fee s δ * D.price (rawRadius s δ) * V.price (rawRadius s δ) * ε^4 := by
  obtain ⟨z,k⟩ := (tensor_test mv W src hb D V i j a c).original mv W src hb
  obtain ⟨p,d,_⟩ := physical_disc src
  rw [pair_mean mv W D V i j a c (div_pos d p)] at k
  have y := mul_le_mul_of_nonneg_left (D.pair_price V (raw_radius s d) i j a c)
    (mul_nonneg zero_le_two (fee_nonneg s d))
  refine ⟨z,?_⟩
  have eq (x y : ℂ) : 2*x-y = 2*(x-y/2) := by ring
  rw [double,eq,norm_mul,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left k zero_le_two).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ ε^4)).trans
    (le_of_eq (by ring)))
  unfold fee
  norm_num
  ring

#print axioms raw_radius
#print axioms double
#print axioms trace_test
#print axioms tensor_test
#print axioms trace_price
#print axioms tensor_price
end Leg
end YMCS.Torus.WilsonLoop.Marked.Ball
