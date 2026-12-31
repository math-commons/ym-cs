import PeriodicBump
/-!
# Uniform exponential moments in lattice units
-/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical
namespace YMCS.CloverTail.Spatial
open Convolution
open YMCS.Torus
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum (gap)
open YMCS.Ward.Path (offset locate)
variable {N : Shape}

theorem geom_price {a : ℝ} (h : 0 < a) :
    (1+exp (-a))/(1-exp (-a)) ≤ 1+2/a := by
  have t : 1 < exp a := Real.one_lt_exp_iff.mpr h
  calc
    _ = 1 + 2/(exp a - 1) := by
      rw [Real.exp_neg]
      have b := sub_pos.mpr t
      have c : 0 < 1 - (exp a)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ t)
      field_simp
      ring
    _ ≤ _ := by
      have ha : a ≤ exp a - 1 := by linarith [Real.add_one_le_exp a]
      gcongr

def lattice (c : ℝ) := (1 + 6/c)^3
lemma lattice_pos {c : ℝ} (hc : 0 < c) : 0 < lattice c := by unfold lattice; positivity

theorem exp_sum (x : Site N) {s c : ℝ} (hs : 1 ≤ s) (hc : 0 < c) :
    ∑ y, exp (-c * (gap x y / s)) ≤ lattice c * s^3 := by
  have p : 0 < s := by linarith
  have q : 0 < c/s := by positivity
  have a := YMCS.RootCount.shells (N:=1) (c:=0) q (gap x)
    (fun y => (0,offset x y))
    (fun _ _ e => WilsonFree.offset_inj _ (Prod.mk.inj e).2)
    (by
      intro y i
      rw [add_zero,gap,dist_comm]
      exact (YMCS.Ward.Path.actualGrid N).axis x y i)
  have b := geom_price (show 0 < c/s/3 by positivity)
  rw [← neg_div] at b
  have d : 1 + 2 / (c/s/3) ≤ (1+6/c) * s := by
    field_simp
    nlinarith
  simp only [YMCS.RootCount.price,mul_zero,exp_zero,Nat.cast_one,one_mul] at a
  refine le_trans (le_of_eq (sum_congr rfl (fun y _ => congrArg exp
    (show -c * (gap x y / s) = -(c/s) * gap x y by ring)))) (a.trans ?_)
  rw [lattice,← mul_pow]
  exact pow_le_pow_left₀ (by
    have z : exp (-(c/s)/3) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have := sub_pos.mpr z
    positivity) (b.trans d) _

def envelope (c : ℝ) := (1+8/c)^4
lemma envelope_pos {c : ℝ} (hc : 0 < c) : 0 < envelope c := by unfold envelope; positivity

theorem polynomial {x c : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    exp (-c*x) * (1+x)^4 ≤ envelope c * exp (-(c/2)*x) := by
  have a := Real.add_one_le_exp (c*x/8)
  have b : 1+x ≤ (1+8/c)*exp (c*x/8) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by positivity))
    field_simp
    nlinarith [mul_nonneg (sq_nonneg c) hx]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) b 4)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_left_comm,← Real.exp_add,envelope]
  congr 2
  ring

lemma gain {x : ℝ} (hx : 0 ≤ x) : (1+x)^order * (1+√x) ≤ 2 * (1+x)^4 := by
  have b : 1 ≤ 1+x := by linarith
  have a := Real.rpow_le_rpow_of_exponent_le b (show order ≤ (3:ℕ) by norm_num [order])
  rw [Real.rpow_natCast] at a
  have e : 1+√x ≤ 2*(1+x) := by nlinarith [Real.sq_sqrt hx]
  calc
    _ ≤ (1+x)^3 * (2*(1+x)) := mul_le_mul a e (by positivity) (by positivity)
    _ = _ := by ring

#print axioms exp_sum
#print axioms polynomial
#print axioms gain

end YMCS.CloverTail.Spatial
end
