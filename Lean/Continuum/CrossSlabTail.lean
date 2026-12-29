import CrossSlabHeat

/-!
# Thermal population above the first r states

Subtracting the ground energy cancels in the rectangular log ratio.
The numerator of the tail estimate retains the full infinite sum.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace

variable {f h b q x y D M t s L : ℝ} {r n : ℕ}
variable {X : ℕ → ℝ} {g : ℝ → ℝ} {F : Box} {τ : ℝ}

def tail (X : ℕ → ℝ) (r : ℕ) (t : ℝ) := ∑' i, thermal X t (i+r)
def fraction (X : ℕ → ℝ) (r : ℕ) (t : ℝ) := tail X r t / mass (thermal X t)
def entropy (g : ℝ → ℝ) (t : ℝ) := 2*g (t/2) - g t

lemma thermal_mass (a : HeatList g X) (p : 0 < t) :
    mass (thermal X t) = exp (g t) / X 0 ^ t := (thermal_sum a p).tsum_eq

lemma tail_nonneg (a : HeatList g X) (r : ℕ) (p : 0 < t) :
    0 ≤ tail X r t := tsum_nonneg fun _ => (thermal_list a p).nn _

lemma mass_split (a : HeatList g X) (r : ℕ) (p : 0 < t) :
    mass (thermal X t) ≤ r + tail X r t := by
  have c := thermal_list a p
  unfold mass
  rw [← c.sum.sum_add_tsum_nat_add r]
  refine add_le_add ?_ le_rfl
  simpa using sum_le_sum (s:=range r) (fun i _ => at_most c i)

lemma ratio_identity (a : HeatList g X) (p : 0 < t) :
    mass (thermal X (t/2))^2 = exp (entropy g t) * mass (thermal X t) := by
  rw [thermal_mass a (half_pos p),thermal_mass a p,entropy,exp_sub,div_pow,
    sq (X 0 ^ _),← Real.rpow_add a.top,add_halves,sq (exp _),← Real.exp_add,two_mul]
  have y := Real.rpow_pos_of_pos a.top t
  have w := exp_pos (g t)
  field_simp

theorem tail_half (a : HeatList g X) (z : Above X r M) (p : 0 < t) :
    tail X r t ≤ exp (-M*(t/2)) * mass (thermal X (t/2)) := by
  have y := thermal_list a p
  have d := half_pos p
  have c := thermal_list a d
  have v : Summable (fun i => thermal X t (i+r)) := (summable_nat_add_iff r).mpr y.sum
  refine hasSum_le ?_ v.hasSum (c.sum.hasSum.mul_left _)
  intro i
  have e : thermal X (t/2) (i+r) ^ (2:ℕ) = thermal X t (i+r) := by
    rw [← Real.rpow_natCast,thermal_power a]
    push_cast
    rw [show (2:ℝ)*(t/2) = t by ring]
  rw [← e,sq]
  exact mul_le_mul (z.term a d (Nat.le_add_left r i)) (c.order (Nat.le_add_right i r))
    (c.nn _) (exp_pos _).le

theorem tail_square (a : HeatList g X) (z : Above X r M) (p : 0 < t) :
    tail X r t ^ 2 ≤ exp (entropy g t - M*t) * mass (thermal X t) := by
  refine (pow_le_pow_left₀ (tail_nonneg a r p) (tail_half a z p) 2).trans_eq ?_
  rw [mul_pow,ratio_identity a p,← mul_assoc,sq (exp _),← exp_add,← exp_add]
  congr 2
  ring

lemma half_exp (s : ℝ) : exp (s/2)^2 = exp s := by
  rw [sq,← exp_add,add_halves]

theorem fraction_bound (a : HeatList g X) (z : Above X r M) (p : 0 < t) :
    fraction X r t ≤ exp ((entropy g t - M*t)/2) := by
  have e := mass_one (thermal_list a p)
  have d := one_pos.trans_le e
  rw [fraction,div_le_iff₀ d]
  apply le_of_sq_le_sq _ (mul_nonneg (exp_pos _).le d.le)
  rw [mul_pow,half_exp]
  exact (tail_square a z p).trans (mul_le_mul_of_nonneg_left
    (by nlinarith : mass (thermal X t) ≤ mass (thermal X t)^2) (exp_pos _).le)

/-- Any divergent excess of the exclusion exponent over the log ratio
suffices, including at the borderline of equal linear coefficients. -/
theorem fraction_vanish {α : Type} {H : Filter α} {w m : α → ℝ} {G : α → ℝ → ℝ}
    {Y : α → ℕ → ℝ} (a : ∀ᶠ i in H, HeatList (G i) (Y i) ∧ Above (Y i) r (m i) ∧ 0 < w i)
    (d : Tendsto (fun i => m i * w i - entropy (G i) (w i)) H atTop) :
    Tendsto (fun i => fraction (Y i) r (w i)) H (𝓝 0) := by
  have e := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (d.atTop_div_const (by norm_num : (0:ℝ) < 2)))
  refine squeeze_zero' ?_ ?_ e
  · filter_upwards [a] with i h
    exact div_nonneg (tail_nonneg h.1 _ h.2.2)
      (one_pos.trans_le (mass_one (thermal_list h.1 h.2.2))).le
  filter_upwards [a] with i h
  refine (fraction_bound h.1 h.2.1 h.2.2).trans_eq ?_
  simp only [Function.comp_apply,← neg_div,neg_sub]

end YMCS.Five.Exterior.Slab
