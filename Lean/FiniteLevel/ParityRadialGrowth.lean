import ParityRadialMoment
/-!
# From homogeneous unit estimates to bounds for the seven moments
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset Metric
open scoped Classical RealInnerProductSpace ENNReal
namespace YMCS.Conditioned
open Triple
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι] {r : ℝ}
variable {f g : (ι → E) → ℝ} {A B : ℝ} {k j : ℕ}

structure Growth {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    (f : (ι → E) → ℝ) (A : ℝ) (k : ℕ) : Prop where
  pos : 0 ≤ A
  cont : Continuous f
  cost : ∀ X, |f X| ≤ A * (radial X)^k

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem homogeneous_bound (pos : 0 ≤ A) (cont : Continuous f)
    (scale : ∀ (t : ℝ) X, f (t • X) = t^2 * f X)
    (unit : ∀ X, (∀ i, ‖X i‖ ≤ 1) → |f X| ≤ A) :
    Growth f A 1 := by
  refine ⟨pos,cont,fun X => ?_⟩
  rw [pow_one]
  by_cases e : X = 0
  · subst X
    have z := scale 0 0
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at z
    rw [z,abs_zero]
    exact mul_nonneg pos (radial_nonneg _)
  have w : 0 < ‖X‖ := norm_pos_iff.mpr e
  have u (i : ι) : ‖(‖X‖⁻¹ • X) i‖ ≤ 1 := by
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr w.le)]
    exact (inv_mul_le_iff₀ w).mpr (by simpa using norm_le_pi_norm X i)
  have h := unit _ u
  rw [scale,abs_mul,abs_of_nonneg (sq_nonneg _),inv_pow,inv_mul_le_iff₀ (pow_pos w _)] at h
  have b : ‖X‖ ≤ Real.sqrt (radial X) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    exact Real.le_sqrt_of_sq_le (single_le_sum (f:=fun j => ‖X j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  apply h.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ w.le b 2).trans_eq (Real.sq_sqrt (radial_nonneg _))) pos

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Growth.mul (p : Growth f A k) (q : Growth g B j) :
    Growth (fun X => f X * g X) (A*B) (k+j) := by
  refine ⟨mul_nonneg p.pos q.pos,p.cont.mul q.cont,fun X => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (p.cost X) (q.cost X) (abs_nonneg _)
    (mul_nonneg p.pos (pow_nonneg (radial_nonneg _) _))

lemma Growth.integrable (p : Growth f A k) : Integrable f (full ι E) := by
  apply ((radial_moment E ι k).1.const_mul A).mono' p.cont.aestronglyMeasurable
  exact Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact p.cost X

def base (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :=
  1 + onePower V 2 + onePower V 4 + onePower V 6

lemma base_bound (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    onePower E (k+k) ≤ base E ^ (k+k) := by
  have a := onePower_pos (E:=E) 2
  have b := onePower_pos (E:=E) 4
  have c := onePower_pos (E:=E) 6
  have u : 1 ≤ base E := by unfold base; linarith
  refine le_trans ?_ (le_self_pow₀ u (by omega : k+k ≠ 0))
  unfold base
  rcases hk with rfl|rfl|rfl <;> norm_num <;> linarith

theorem Growth.moment (p : Growth f A k) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    Moment (full ι E) f (A * ((Fintype.card ι:ℝ) * base E)^k) := by
  have b : 1 ≤ base E := by
    unfold base
    linarith [onePower_pos (E:=E) 2,onePower_pos (E:=E) 4,onePower_pos (E:=E) 6]
  have h := p.mul p
  refine ⟨mul_nonneg p.pos (by positivity),p.integrable,?_,?_⟩
  · simpa only [sq] using h.integrable
  simp only [sq]
  have t (X : ι → E) := (le_abs_self _).trans (h.cost X)
  obtain ⟨i,u⟩ := radial_moment E ι (k+k)
  refine (integral_mono h.integrable (i.const_mul (A*A)) t).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (u.trans (mul_le_mul_of_nonneg_left (base_bound hk) (by positivity))) (mul_self_nonneg A)).trans_eq ?_
  rw [← mul_pow,pow_add]
  ring

#print axioms homogeneous_bound
#print axioms Growth.moment
end YMCS.Conditioned
end
