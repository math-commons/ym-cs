import PolynomialWitness
/-!
# Periodic sums and inversion for shifted matrices
All indices use the same character convention as the scalar seam test.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open scoped ComplexConjugate
variable {q : ℕ}

lemma periodic_sum {E : Type*} [AddCommGroup E] (f : ℤ → E)
    (h : Function.Periodic f (q:ℤ)) (z : ℤ) :
    ∑ i ∈ range q, f (i+z) = ∑ i ∈ range q, f i := by
  let G (a : ℤ) := ∑ i ∈ range q, f (i+a)
  have step (a : ℤ) : G (a+1) = G a := by
    have v := sum_range_succ' (fun i : ℕ => f (i+a)) q
    rw [sum_range_succ,add_comm (q:ℤ) a,h] at v
    simp only [Nat.cast_zero,zero_add,Nat.cast_succ,add_right_comm (_:ℤ) 1] at v
    simpa only [G,add_assoc] using (add_right_cancel v).symm
  change G z = _
  induction z using Int.induction_on with
  | zero => simp [G]
  | succ n ih => rw [step,ih]
  | pred n ih => rw [← step,sub_add_cancel,ih]

lemma angle_period (p : 0 < q) (s : ℤ) :
    Function.Periodic (fun m => angle q (s*m)) (q:ℤ) := by
  intro z
  dsimp only
  rw [mul_add,add,(primitive p _).mpr (dvd_mul_left _ _),mul_one]

lemma angle_star (q : ℕ) (a : ℤ) : conj (angle q a) = angle q (-a) := by
  have v : angle q a ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ v
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm,← add,add_neg_cancel]
  simp [angle]

lemma sum_angle (p : 0 < q) (z : ℤ) :
    ∑ i : Fin q, angle q (i.val*z) = if (q:ℤ) ∣ z then (q:ℂ) else 0 := by
  simp_rw [multiple]
  split
  next d => simp [(primitive p _).mpr d]
  next d =>
    have e : angle q z ^ q = 1 := by
      rw [← multiple,primitive p]
      exact dvd_mul_right _ _
    have a := geom_sum_mul (angle q z) q
    rw [e,sub_self] at a
    rw [Fin.sum_univ_eq_sum_range (fun i => angle q z ^ i)]
    exact (mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr (mt (primitive p _).mp d))

lemma periodic_congr {E : Type*} {f : ℤ → E} (h : Function.Periodic f (q:ℤ))
    {a b : ℤ} (v : Int.ModEq (q:ℤ) a b) : f a = f b := by
  obtain ⟨k,r⟩ := Int.modEq_iff_dvd.mp v
  rw [mul_comm] at r
  exact ((h.int_mul k) a).symm.trans (congrArg f (by rw [Int.cast_id,← r]; abel))

end Momentum

#print axioms Momentum.periodic_sum
#print axioms Momentum.angle_period
#print axioms Momentum.angle_star
#print axioms Momentum.sum_angle
#print axioms Momentum.periodic_congr

end FiveBox
end YMCS.Marked.FiniteLevel
