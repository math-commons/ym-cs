import TileCompare
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open scoped ComplexConjugate
variable [Fintype I] [Nonempty I]


def expectation (I : Type) [Fintype I] : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ i, f i) / Fintype.card I
  map_add' f g := by simp [sum_add_distrib,add_div]
  map_smul' t f := by simp [← mul_sum,mul_div_assoc]

lemma constant_mean (a : ℝ) : expectation I (fun _ => a) = a := by
  change (∑ _i : I, a)/(Fintype.card I:ℝ) = _
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

lemma mean_le {f : I → ℝ} (h : ∀ i, |f i| ≤ a) :
    |expectation I f| ≤ a := by
  change |(∑ i, f i)/(Fintype.card I:ℝ)| ≤ a
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < Fintype.card I)]
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) fun i _ => h i)) (by positivity)).trans_eq ?_
  exact constant_mean a

def barycenter (F : I → SU) := Prediction.avg (fun _ => (Fintype.card I:ℂ)⁻¹)
  (fun i => (F i).val)

omit [Nonempty I] in
lemma imag_mean (F : I → SU) (c : Axis) :
    imag c (barycenter F) = expectation I (fun i => sinPart (F i) c) := by
  have q : barycenter F = (Fintype.card I:ℝ)⁻¹ • ∑ i, (F i).val := by
    ext i j
    simp [barycenter,Prediction.avg,Matrix.sum_apply,Complex.real_smul,Finset.mul_sum]
  rw [q,map_smul,map_sum]
  exact (inv_mul_eq_div _ _)

omit [Nonempty I] in
theorem size_norm (F : I → SU) :
    Prediction.size (barycenter F) = ‖barycenter F‖ := by
  let X := barycenter F
  have k : QuaternionForm X := average_mem _ (by intro; simp) F
  have p : 0 ≤ X.det.re := by
    rw [quaternion_det k,Complex.ofReal_re]
    exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  change √X.det.re = ‖X‖
  have g : (star X)*X = X.det.re • (1:Block) := by
    change Xᴴ * X = _
    rw [quaternion_adjugate k,adjugate_mul,quaternion_det k,Complex.ofReal_re,Complex.coe_smul]
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg X)]
  rw [sq,← CStarRing.norm_star_mul_self,g,norm_smul,norm_one,mul_one,Real.norm_eq_abs,
    abs_of_nonneg p]

end
end YMCS.Torus.Squares
