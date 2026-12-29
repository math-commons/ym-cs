import PeakLocalLeak
/-!
# The localized equations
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

def LocalEqs (U : Field M) (h : ℝ) (F : Axis → Uniform M) (χ : Site M → ℝ) (p : ℝ) :=
  ∀ x, χ x ≠ 0 → ‖Shift.div h (direct U) F x‖ ≤ p ∧
    ∀ i j, ‖curl h (direct U) F i j x‖ ≤ p

lemma LocalEqs.mul (f : LocalEqs U h F χ p) (x : Site M) :
    ‖χ x • Shift.div h (direct U) F x‖ ≤ |χ x| * p ∧
      ∀ i j, ‖χ x • curl h (direct U) F i j x‖ ≤ |χ x| * p := by
  by_cases z₀ : χ x = 0
  · simp [z₀]
  have key (X : Colour.Triple) (a : ‖X‖ ≤ p) : ‖χ x • X‖ ≤ |χ x| * p := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left a (abs_nonneg _)
  exact ⟨key _ (f x z₀).1,fun i j => key _ ((f x z₀).2 i j)⟩

theorem LocalEqs.curl_le (f : LocalEqs U h F χ p) (x : Site M) (i j : Axis) :
    ‖curl h (transport U) (band χ F) i j x‖ ≤ |χ x| * p + 2*√(leak χ h F x) := by
  have eq : curl h (transport U) (band χ F) i j x =
      χ x • curl h (direct U) F i j x +
        (plus χ h x i • direct U i (F j) x - plus χ h x j • direct U j (F i) x) := by
    simp only [curl,band,PiLp.sub_apply,Pi.sub_apply,forward_rule,smul_sub]
    abel
  rw [eq,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((f.mul x).2 i j)
    ((norm_sub_le _ _).trans (add_le_add (forward_error _ _ _ _ _ _ _)
      (forward_error _ _ _ _ _ _ _))))

theorem LocalEqs.div_le (f : LocalEqs U h F χ p) (x : Site M) :
    ‖Shift.div h (transport U) (band χ F) x‖ ≤ |χ x| * p + 3*√(leak χ h F x) := by
  have eq : Shift.div h (transport U) (band χ F) x =
      χ x • Shift.div h (direct U) F x +
        ∑ i, minus χ h x i • (direct U i).symm (F i) x := by
    simp only [Shift.div,band,WithLp.ofLp_sum,Finset.sum_apply,back_rule,sum_add_distrib,smul_sum]
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add (f.mul x).1 ((norm_sum_le _ _).trans ?_))
  exact (sum_le_sum (s:=univ) fun i _ => backward_error U χ h F x i i).trans_eq
    (by simp [Axis,nsmul_eq_mul])

#print axioms LocalEqs.curl_le
#print axioms LocalEqs.div_le

end YMCS.Peak.Lattice
