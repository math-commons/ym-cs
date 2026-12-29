import CloverRotation

/-! Two reversed hops are compensated by one Pauli matrix. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Matrix WilsonFree
open scoped ComplexConjugate
namespace Half
variable (k₀ : Axis)

def pts : Point N ≃ Point N := Equiv.prodCongr (pointMap k₀) (Equiv.refl _)
def states : State N ≃ State N := Equiv.prodCongr (pointMap k₀) (Equiv.refl _)

lemma along (U : Field N) (x y : Point N) :
    jump (rotateLinks k₀ U) k₀ x y = jump U k₀ (pts k₀ x) (pts k₀ y) := by
  have inj : Function.Injective (mirror (N := N) k₀) := (pointMap k₀).injective
  change Torus.shift (rotateLinks k₀ U) k₀ x.1 y.1 x.2 y.2 =
    Torus.shift U k₀ (mirror k₀ x.1) (mirror k₀ y.1) x.2 y.2
  simp only [Torus.shift,← step_along k₀,inj.eq_iff,rotateLinks,maybeInv,if_true,
    rolled,root_stays]
  simp [seam,mirror]

lemma reversed {i : Axis} (e : i ≠ k₀) (x y : Site N) :
    step (mirror k₀ y) i = mirror k₀ x ↔ step x i = y := by
  have i₁ : Function.Injective (mirror (N := N) k₀) := (pointMap k₀).injective
  have i₂ : Function.Injective (fun v : Site N => step v i) :=
    fun _ _ h => add_right_cancel h
  rw [← root_step k₀ e x]
  exact i₂.eq_iff.trans (by rw [root_across k₀ e,i₁.eq_iff,eq_comm])

lemma across {i : Axis} (e : i ≠ k₀) (U : Field N) (x y : Point N) :
    jump (rotateLinks k₀ U) i x y = conj (jump U i (pts k₀ y) (pts k₀ x)) := by
  change Torus.shift (rotateLinks k₀ U) i x.1 y.1 x.2 y.2 =
    conj (Torus.shift U i (mirror k₀ y.1) (mirror k₀ x.1) y.2 x.2)
  simp only [Torus.shift,reversed k₀ e,rotateLinks,rolled,maybeInv,if_neg e]
  split
  next h =>
    rw [← h,← root_across k₀ e,same_seam,map_mul,← Complex.star_def,sign_star]
    rfl
  exact (map_zero _).symm

lemma flip_kick (i : Axis) (U : Field N) (x y : Point N) :
    gamma k₀ * kick false i (jump (rotateLinks k₀ U) i x y)
        (conj (jump (rotateLinks k₀ U) i y x)) =
      kick false i (jump U i (pts k₀ x) (pts k₀ y))
        (conj (jump U i (pts k₀ y) (pts k₀ x))) * gamma k₀ := by
  by_cases e : i=k₀
  · subst i
    simp only [along,kick,change,Bool.false_eq_true,if_false,Matrix.mul_add,Matrix.add_mul,
      mul_smul_comm,smul_mul_assoc,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
  simp only [across k₀ e,starRingEnd_self_apply,kick,change,Bool.false_eq_true,if_false,
    Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_one,Matrix.one_mul,gamma_pair k₀ i (Ne.symm e),sub_neg_eq_add]
  rw [← sub_eq_add_neg]
  exact add_comm _ _

lemma intertwine (U : Field N) (x y : Point N) :
    gamma k₀ * fiber false (rotateLinks k₀ U) x y =
      fiber false U (pts k₀ x) (pts k₀ y) * gamma k₀ := by
  rw [fiber,fiber,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Equiv.apply_eq_iff_eq,mul_smul_comm,smul_mul_assoc,
    Matrix.mul_one,Matrix.one_mul,flip_kick]

lemma dirac_map (U : Field N) :
    spin N (gamma k₀) * dirac (rotateLinks k₀ U) =
      (dirac U).submatrix (states k₀) (states k₀) * spin N (gamma k₀) := by
  ext ⟨x,c,s⟩ ⟨y,d,t⟩
  let u : Point N := (x,c)
  let v : Point N := (y,d)
  have h := congrArg (fun A : Two => A s t) (intertwine k₀ U u v)
  change (spin N (gamma k₀) * dirac (rotateLinks k₀ U)) (state u s) (state v t) =
    ((dirac U).submatrix (states k₀) (states k₀) * spin N (gamma k₀)) (state u s) (state v t)
  rw [spin_left _ _ u v s t,spin_right _ _ u v s t]
  simp only [mul_apply,fiber_entry] at h
  exact h

theorem invariant_det (U : Field N) : (dirac (rotateLinks k₀ U)).det = (dirac U).det := by
  have s : spin N (gamma k₀) * spin N (gamma k₀) = 1 := by rw [spin_mul,gamma_sq,spin_one]
  have v := congrArg Matrix.det s
  rw [det_mul,det_one] at v
  have h := congrArg Matrix.det (dirac_map k₀ U)
  rw [det_mul,det_mul,det_submatrix_equiv_self,mul_comm (dirac U).det] at h
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one v) h

end Half

end YMCS.Marked
end
