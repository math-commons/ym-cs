import JetNormalized
/-!
# A finite Gaussian formula for the first direct interaction correction

Both single-mark means must be differentiated when centering the
product. The partition term involves the uncentered quadratic product.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)

variable (e : Fin 2 ↪ ι) (t : α → Option (Fin 2)) (sup : Support V e t)

include row hv sup

theorem sample_cov (q : Quiet V t v) :
    sample (grade V t) (character v hv) 0 (pair V P s e t) =
      covariance (gaussian ι P) (quadField V P t v s 0) (quadField V P t v s 1) := by
  rw [pair_sample V P v s row hv e t sup q]
  exact gaussian_pair V P v s row hv e t sup q

set_option maxHeartbeats 800000 in
theorem direct_six (q : Quiet V t v) :
    shell (highOrder V) (selection V P e t v s volume) 6 =
      pairResponse V P t v s 0 1 := by
  have h := congrArg (sample (grade V t) (character v hv) 2) (both_eq V P s row e t sup)
  rw [mul2 _ _ (grade_add V t),sample_Z_zero V P t v s row hv,
    sample_Z_two V P t v s row hv,one_mul,map_add,map_add,map_add,
    mul2 _ _ (grade_add V t),mul1 _ _ (grade_add V t),mul0 _ _ (grade_add V t)] at h
  simp only [pair_odd V P v s row hv e t sup q,mean_odd V P t v s row hv e sup q,
    sample_base V P t v s row hv e sup q,sample_response V P t v s row hv e sup q,
    sample_cov V P v s row hv e t sup q,zero_mul,mul_zero,add_zero] at h
  rw [pair_sample V P v s row hv e t sup q,both,
    ← ContinuousLinearMap.integral_comp_comm _ (both_int V P t s row 0 1)] at h
  simp_rw [both_sample V P t v s row hv q] at h
  rw [covariance] at h
  rw [show 6 = 4+2 from rfl]
  unfold pairResponse
  rw [h]
  unfold base
  ring

#print axioms direct_six
end YMCS.Curvature.Jet.Response
end
