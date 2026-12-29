import ExteriorMass
import ExteriorTail
import ExteriorDecay
/-! The exterior polynomial on actual heat lists at every positive real time. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {w : ℕ → ℝ} {s : Finset ℕ} {i m : ℕ}

variable {X : ℕ → ℝ} {f : ℝ → ℝ}

def thermal (X : ℕ → ℝ) (t : ℝ) (i : ℕ) := X i ^ t / X 0 ^ t

lemma thermal_sum (a : HeatList f X) (ht : 0 < t) :
    HasSum (thermal X t) (exp (f t) / X 0 ^ t) :=
  (a.2.2 t ht).div_const _

theorem thermal_list (a : HeatList f X) (ht : 0 < t) : UnitList (thermal X t) :=
  ⟨fun _ => div_nonneg (rpow_nonneg (a.1 _) _) (rpow_nonneg (a.1 _) _),
    div_self (rpow_pos_of_pos a.top t).ne',
    fun _ _ d => div_le_div_of_nonneg_right (rpow_le_rpow (a.1 _) (a.2.1 d) ht.le)
      (rpow_nonneg (a.1 _) _),(thermal_sum a ht).summable⟩

lemma thermal_power (a : HeatList f X) (t s : ℝ) (i : ℕ) :
    thermal X t i ^ s = thermal X (s*t) i := by
  unfold thermal
  rw [Real.div_rpow (rpow_nonneg (a.1 _) _) (rpow_nonneg (a.1 _) _),
    ← rpow_mul (a.1 _),← rpow_mul (a.1 _),mul_comm t]

lemma thermal_double (a : HeatList f X) (ht : 0 < t) (p : ℕ) :
    u (thermal X (2*t)) p ≤ (u (thermal X t) p)^2 := by
  rw [show thermal X (2*t) = (fun i => thermal X t i ^ (2:ℕ)) by
    funext i; rw [← thermal_power a]; norm_cast]
  exact u_square (thermal_list a ht) p

lemma moments_eq (a : HeatList f X) (ht : 0 < t) (hm : 0 < m) :
    moments (thermal X t) m = exp (f (m*t)) / (X 0 ^ t)^m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have v (i : ℕ) : thermal X t i ^ m = thermal X (m*t) i := by
    rw [← thermal_power a,rpow_natCast]
  simp_rw [moments,v]
  rw [(thermal_sum a (mul_pos hp ht)).tsum_eq,mul_comm (m:ℝ) t,rpow_mul (a.1 _),rpow_natCast]

lemma power_bound (a : HeatList f X) (ht : 0 < t) (hm : 0 < m) :
    exp (f (m*t)) ≤ exp (f t)^m := by
  have h := thermal_list a ht
  have q : moments (thermal X t) m ≤ mass (thermal X t)^m := by
    have d (i : ℕ) : thermal X t i ^ m ≤ thermal X t i * mass (thermal X t) ^ (m-1) := by
      have v := pow_le_pow_left₀ (h.nn i) (show thermal X t i ≤ mass (thermal X t)
        from (at_most h i).trans (mass_one h)) (m-1)
      conv_lhs => rw [← Nat.sub_add_cancel hm,pow_succ']
      exact mul_le_mul_of_nonneg_left v (h.nn i)
    have e := hasSum_le d (powers_sum h hm).hasSum
      (h.sum.hasSum.mul_right (mass (thermal X t)^(m-1)))
    simpa only [mass,← pow_succ',Nat.sub_add_cancel hm,moments] using e
  rw [moments_eq a ht hm,mass,(thermal_sum a ht).tsum_eq,div_pow] at q
  exact (div_le_div_iff_of_pos_right (pow_pos (rpow_pos_of_pos a.top t) m)).mp q

lemma thermal_gap (a : HeatList f X) (ht : 0 < t) (hr : 0 < r)
    (h : u (thermal X t) (r+1) ≤ exp (-(r:ℝ)*δ*t))
    (j : ℕ) (hj : r ≤ j) (v : 0 < X j) : δ ≤ energy X j - energy X 0 := by
  have b := thermal_list a ht
  have q := (pow_le_pow_left₀ (b.nn j) (b.order hj) r).trans ((u_top b r).trans h)
  have e : exp (-t * (energy X j - energy X 0)) = thermal X t j := by
    rw [mul_sub,exp_sub,heat_term v,heat_term a.top]; rfl
  rw [← e,← exp_nat_mul,exp_le_exp] at q
  have z : (0:ℝ) < r := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ (mul_pos z ht)
  linarith

end Exterior
end YMCS.Five
end
