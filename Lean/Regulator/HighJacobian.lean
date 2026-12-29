import RadialJacobian
import FirstDeterminant

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

variable {F : Space2 l M → ℝ} (W : Form F)
variable {m H : ℝ} (s : Scale l m H) {U : Field (fine l M)}
    (b : Controls m H W) (a : Reach (anchor l M) W.op 26) (c : Small s.η U)

def amp (s : Scale l m H) := s.σ * gain l m H s.α
def allowed (s : Scale l m H) := min s.limit ((4*amp s)⁻¹)

lemma amp_pos : 0 < amp s := mul_pos s.window.hp (gain_pos s.decay _)

lemma allowed_pos : 0 < allowed s :=
  lt_min s.scale_pos (inv_pos.mpr (mul_pos (by norm_num) (amp_pos s)))

lemma room {z : ℝ} (k : z ≤ allowed s) : amp s*z ≤ 1/4 := by
  have t := amp_pos s
  exact (mul_le_mul_of_nonneg_left (k.trans (min_le_right _ _)) t.le).trans_eq (by field_simp)

def lengthSeries (W : Form F) (s : Scale l m H) (z : ℝ) (j : Free l M) :=
  ∑ i, (s.σ • whitened W z j i)^2

def jacSeries (W : Form F) (s : Scale l m H) (z : ℝ) (j : Free l M) :=
  Radial.jac (lengthSeries W s z j)

def priceJac (s : Scale l m H) (z : ℝ) := 8 * (3*(amp s*z)^2)

include b a in
lemma length_bound {z : ℝ} (p : 0 ≤ z) (j : Free l M) :
    BoundAt s j.val.1 (lengthSeries W s z j) (3*(amp s*z)^2) := by
  have f (i) : cost (w (markAt l M) s.disk.data.pos.le {locate j.val.1})
      (s.σ • whitened W z j i) ≤ amp s*z := by
    rw [scaleCost,abs_of_pos s.window.hp,amp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (whitened_cost W s.decay b a _ p s.rate _ _) s.window.hp.le
  rw [BoundAt,lengthSeries]
  refine (sumCost _ _ _).trans ((sum_le_sum fun i _ => Radial.raise _ _ _ (f i)
    (mul_nonneg (amp_pos _).le p) 2).trans_eq ?_)
  simp [Axis]

lemma length_eval (z : ℝ) (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1) (j : Free l M) :
    evaluate (unitPoint u h) (lengthSeries W s z j) = (‖offset W (s.σ*z) (wave u) j‖:ℂ) ^ 2 := by
  have g (i : Axis) : evaluate (unitPoint u h) (whitened W z j i) =
      ↑(offset W z (wave u) j i) := by
    have t := eval_high W u h z j.val i
    rwa [highInput,dif_neg j.property,fill,dif_neg j.property] at t
  have e : offset W (s.σ*z) (wave u) = s.σ • offset W z (wave u) := by rw [offset,offset,smul_smul]
  rw [lengthSeries,e,← Complex.ofReal_pow,EuclideanSpace.norm_sq_eq]
  simp only [map_sum,map_pow,map_smul,g,PiLp.smul_apply,smul_eq_mul,Complex.real_smul,
    Real.norm_eq_abs,sq_abs,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_mul]

include b a in
theorem full_jacobian {z : ℝ} (p : 0 ≤ z) (k : z ≤ allowed s) :
    (∀ j : Free l M, BoundAt s j.val.1 (jacSeries W s z j) (priceJac s z)) ∧
    ∀ (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1),
      Complex.exp (∑ j, evaluate (unitPoint u h) (jacSeries W s z j)) =
        ↑(haarSin (offset W (s.σ*z) (wave u))) := by
  have e := pow_le_pow_left₀ (mul_nonneg (amp_pos s).le p) (room s k) 2
  have t (j : Free l M) := Radial.jac_bound _ _ _
    (show cost _ _ ≤ _ from length_bound W s b a p j) (by positivity) (by linarith)
  refine ⟨fun j => (t j).1,?_⟩
  intro u h
  rw [Complex.exp_sum,haarSin,Complex.ofReal_prod]
  exact prod_congr rfl fun j _ => (t j).2 _ _ (length_eval W s z u h j)


end
end YMCS.Torus.Vacuum.Slice
