import CrossSlabTail

/-!
# From a small thermal tail to the exterior coefficient

Every term of degree r+1 uses at least one label outside the first r.
Bounding its remaining factors by powers of total mass works with any
splitting inside the low band.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace

variable {f h b q x y D M t s L : ℝ} {r n : ℕ}
variable {X : ℕ → ℝ} {g : ℝ → ℝ} {F : Box} {τ : ℝ}

variable {w : ℕ → ℝ}

lemma elem_short (w : ℕ → ℝ) (n r : ℕ) (v : n < r) : elem w r (range n) = 0 := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ i => simp [elem]
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [range_add_one,elem_insert _ _ notMem_range_self,ih _ (by omega),ih _ (by omega),
        mul_zero,zero_add]

lemma elem_mass (h : UnitList w) (r : ℕ) (s : Finset ℕ) :
    elem w r s ≤ mass w ^ r := by
  induction r generalizing s with
  | zero => simp [elem]
  | succ r ih =>
    have p := one_pos.trans_le (mass_one h)
    rw [elem]
    refine (div_le_self (sum_nonneg fun i _ => mul_nonneg (h.nn i) (elem_nn h.nn _ _))
      (by simp : 1 ≤ (r:ℝ)+1)).trans ?_
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih (s.erase i)) (h.nn i)).trans ?_
    rw [← sum_mul,pow_succ']
    exact mul_le_mul_of_nonneg_right (h.sum.sum_le_tsum _ (fun i _ => h.nn i))
      (pow_nonneg p.le _)

lemma elem_outside (h : UnitList w) (r n : ℕ) :
    elem w (r+1) (range (r+n)) ≤ (∑ i ∈ range n, w (i+r)) * mass w ^ r := by
  induction n with
  | zero => simp [elem_short w r (r+1) (by omega)]
  | succ n ih =>
    rw [← Nat.add_assoc r n 1,range_add_one,elem_insert _ _ notMem_range_self,
      sum_range_succ,add_mul,add_comm n r]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (elem_mass h r _) (h.nn _))

lemma u_outside (h : UnitList w) (r : ℕ) :
    u w (r+1) ≤ (∑' i, w (i+r)) * mass w ^ r := by
  apply le_of_tendsto' (u_limit h _)
  intro n
  have d : Summable (fun i => w (i+r)) := (summable_nat_add_iff r).mpr h.sum
  refine (growing h.nn _ (Nat.le_add_left n r)).trans ((elem_outside h r n).trans ?_)
  exact mul_le_mul_of_nonneg_right (d.sum_le_tsum _ (fun i _ => h.nn _))
    (pow_nonneg (one_pos.trans_le (mass_one h)).le _)

lemma mass_ceiling (a : HeatList g X) (p : 0 < t)
    (v : fraction X r t ≤ s) (l : s * degree r ≤ 1) (j : 0 < r) :
    mass (thermal X t) ≤ degree r := by
  have d := one_pos.trans_le (mass_one (thermal_list a p))
  have c := mass_split a r p
  have y : 1 < degree r := by unfold degree; simp [j]
  have z : s < 1 := by
    by_contra! q
    exact y.not_ge ((le_mul_of_one_le_left (one_pos.trans y).le q).trans l)
  rw [fraction,div_le_iff₀ d] at v
  apply le_of_mul_le_mul_left _ (sub_pos.mpr z)
  unfold degree at *
  linarith

theorem u_fraction (a : HeatList g X) (p : 0 < t) (e : 0 ≤ s)
    (v : fraction X r t ≤ s) (l : s * degree r ≤ 1) (j : 0 < r) :
    u (thermal X t) (r+1) ≤ s * degree r ^ (r+1) := by
  have c := thermal_list a p
  have m := mass_ceiling a p v l j
  have d := one_pos.trans_le (mass_one c)
  rw [fraction,div_le_iff₀ d] at v
  refine (u_outside c r).trans ((mul_le_mul_of_nonneg_right v (pow_nonneg d.le r)).trans ?_)
  rw [mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.le m _) e

def overhead (r : ℕ) :=
  2 * (((r:ℝ)+1) * log (degree r) + 4 * log (cost r))

lemma allowance_log (r : ℕ) (M t : ℝ) :
    log (allowance r M t) = -(r:ℝ)*M*t - 4*log (cost r) := by
  rw [allowance,log_div (exp_pos _).ne' (pow_pos (cost_pos _) _).ne',log_pow,log_exp]
  norm_num

lemma allowance_one (r : ℕ) (p : 0 < t) (m : 0 < M) : allowance r M t ≤ 1 := by
  have x := one_le_pow₀ (cost_one r) (n:=4)
  refine (div_le_self (exp_pos _).le x).trans (exp_le_one_iff.mpr ?_)
  rw [neg_mul,neg_mul]
  exact neg_nonpos.mpr (by positivity)

theorem exterior_bound (a : HeatList g X) (p : 0 < t) (j : 0 < r) (z : Above X r M)
    {μ : ℝ} (m : 0 < μ)
    (i : entropy g t + overhead r + 2*r*μ*t ≤ M*t) :
    u (thermal X t) (r+1) ≤ allowance r μ t := by
  let s := exp ((entropy g t - M*t)/2)
  have d := one_pos.trans_le (degree_one r)
  have b : 0 < s := exp_pos _
  have l : s * degree r ^ (r+1) ≤ allowance r μ t := by
    rw [← log_le_log_iff (mul_pos b (pow_pos d _)) (allowance_pos ..),log_mul b.ne'
      (pow_pos d _).ne',log_pow,allowance_log]
    unfold s
    rw [log_exp]
    push_cast
    unfold overhead at i
    linarith
  have w : s * degree r ≤ 1 := by
    refine le_trans ?_ (l.trans (allowance_one r p m))
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (degree_one r) (by omega)) b.le
  exact (u_fraction a p b.le (fraction_bound a z p) w j).trans l

end YMCS.Five.Exterior.Slab
