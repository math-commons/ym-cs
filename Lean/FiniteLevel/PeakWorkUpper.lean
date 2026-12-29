import PeakWorkSign
/-!
# An explicit Hilbert form bound from the row moment
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}

variable {A₀ : (Axis → Uniform M) → Uniform M}

theorem Row.whole_bound (f : Row (M:=M) A₀ h K) (hh : 0 < h)
    (size : ∀ j, whole h (F j) ≤ b) : whole h (A₀ F) ≤ K*b := by
  obtain ⟨n,i,y,L,a,p,_,w,d⟩ := f
  have bp := (whole_pos _ _).trans (size 0)
  rw [d]
  refine (whole_sum h _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right w bp))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [whole_scale,whole_slide hh,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((size _).trans (le_mul_of_one_le_left
    bp (one_le_pow₀ (p j)))) (abs_nonneg _)

lemma pairing_pos (h : ℝ) (F : Axis → Uniform M) : 0 ≤ pairing h F F := by
  simp only [pairing,pair_norm_sq]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

lemma pairing_part (h : ℝ) (F : Axis → Uniform M) (i : Axis) :
    whole h (F i) ≤ √(pairing h F F) := by
  apply Real.le_sqrt_of_sq_le
  simp only [pairing,pair_norm_sq]
  exact single_le_sum (f:=fun j => whole h (F j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem Coefficients.form_bound (f : Coefficients P h K) (hh : 0 < h) (hk : 0 ≤ K)
    (F : Axis → Uniform M) :
    form P h F F ≤ (3*K)*pairing h F F := by
  let v := √(pairing h F F)
  rw [form,pairing]
  refine le_trans (b:=∑ _i : Axis, K*v * v) (sum_le_sum ?_) ?_
  · intro i _
    exact (pair_le _ _ _).trans (mul_le_mul ((f i).whole_bound hh (pairing_part _ F))
      (pairing_part _ F i) (whole_pos _ _) (mul_nonneg hk (Real.sqrt_nonneg _)))
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [mul_assoc K,← sq,show v^2 = _ from Real.sq_sqrt (pairing_pos h F)]
  exact (mul_assoc _ _ _).symm.le

#print axioms Row.whole_bound
#print axioms Coefficients.form_bound

end YMCS.Peak.Lattice
