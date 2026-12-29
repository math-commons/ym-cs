import RootMatrix
/-! The induction norm multiplies an exponential by a quadratic
polynomial for each nonroot slot. Constants for the contraction depend
on the transport rate r, and remain bounded as the target rate t goes
to zero. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory
namespace RootGauge
variable {l : ℕ+} {M N : Shape} {r a b V : ℝ}
    (o x : Site (fine l M)) (A : Links (fine l M) (Row M))

open YMCS.AnalyticHistory.Powers
variable {β τ D Z : ℝ} {F : Field (fine l M) → ℝ} {B : Branch l M β τ F}
    {P : Potential l M} {S : EdgeRows l M}

variable {t u v w h : ℝ}

def weight (t x : ℝ) := (1+x)^2 * exp (t*x)
def buffer (r : ℝ) := (1+(r/24)⁻¹)^2

lemma weight_nn (t x : ℝ) : 0 ≤ weight t x := by unfold weight; positivity
lemma buffer_nn (r : ℝ) : 0 ≤ buffer r := by unfold buffer; positivity

lemma weight_one (ht : 0 ≤ t) (hu : 0 ≤ u) : 1 ≤ weight t u :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_exp (by positivity))

lemma weight_mono (ht : 0 ≤ t) (hu : 0 ≤ u) (e : u ≤ v) : weight t u ≤ weight t v := by
  unfold weight
  have hv := hu.trans e
  gcongr

lemma weight_add (t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    weight t (u+v) ≤ weight t u * weight t v := by
  simp only [weight,mul_add,Real.exp_add]
  rw [mul_mul_mul_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by nlinarith) _) (by positivity)

lemma weight_exp (hr : 0 < r) (e : t ≤ r/24) (hu : 0 ≤ u) :
    weight t u ≤ buffer r * exp (r/8*u) := by
  have d : 1+u ≤ (1+(r/24)⁻¹)*exp (r/24*u) := by
    have f : u ≤ (r/24)⁻¹ * exp (r/24*u) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [add_mul,one_mul]
    exact add_le_add (one_le_exp (by positivity)) f
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) d 2)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right e hu)) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,buffer,mul_assoc,sq (exp _),← exp_add,← exp_add]
  congr 2
  ring

lemma three_pieces (hr : 0 < r) (ht : 0 ≤ t) (e : t ≤ r/24)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hh : 0 ≤ h) (d : h ≤ u+v+w) :
    weight t h ≤ buffer r^2 * exp (r/8*u) * exp (r*w) * weight t v := by
  have m : weight t w ≤ buffer r * exp (r*w) := by
    refine (weight_exp hr e hw).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) hw)) (buffer_nn _)
  refine (weight_mono ht hh d).trans ((weight_add _ (add_nonneg hu hv) hw).trans ?_)
  have q := (weight_add t hu hv).trans (mul_le_mul_of_nonneg_right (weight_exp hr e hu)
    (weight_nn _ _))
  exact (mul_le_mul q m (weight_nn _ _) ((weight_nn _ _).trans q)).trans_eq (by ring)

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
