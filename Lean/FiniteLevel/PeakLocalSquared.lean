import PeakLocalResidual
/-!
# The square-sum cost of both localized equations
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}

def weight (χ : Site M → ℝ) := ∑ x, (χ x)^2
def loss (χ : Site M → ℝ) (h : ℝ) (F : Axis → Uniform M) := ∑ x, leak χ h F x

lemma weight_pos (χ : Site M → ℝ) : 0 ≤ weight χ := sum_nonneg fun _ _ => sq_nonneg _
lemma loss_pos (χ : Site M → ℝ) (h : ℝ) (F : Axis → Uniform M) : 0 ≤ loss χ h F :=
  sum_nonneg fun _ _ => leak_pos _ _ _ _

lemma local_sq (f : ∀ x, ‖v x‖ ≤ |χ x| * p + c * √(leak χ h F x)) :
    ‖v‖^2 ≤ 2*p^2*weight χ + 2*c^2*loss χ h F := by
  rw [PiLp.norm_sq_eq_of_L2,weight,loss,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => (pow_le_pow_left₀ (norm_nonneg _) (f x) 2).trans ?_
  have s := sq_nonneg (|χ x| * p - c * √(leak χ h F x))
  nlinarith only [s,congrArg (fun z : ℝ => 2*c^2*z) (Real.sq_sqrt (leak_pos χ h F x)),
    congrArg (fun z : ℝ => 2*p^2*z) (sq_abs (χ x))]

theorem LocalEqs.squared (f : LocalEqs U h F χ p) :
    exterior h (transport U) (band χ F) ≤ 9*p^2*weight χ + 36*loss χ h F ∧
    ‖Shift.div h (transport U) (band χ F)‖^2 ≤ 2*p^2*weight χ + 18*loss χ h F := by
  constructor
  · unfold exterior
    refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      local_sq (fun x => f.curl_le x i j)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    simp [Axis]
    ring
  · exact (local_sq f.div_le).trans_eq (by ring)

#print axioms LocalEqs.squared

end YMCS.Peak.Lattice
