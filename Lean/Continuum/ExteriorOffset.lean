import ExteriorBand
/-! An integer offset fit on the larger spatial square is sufficient.
Each line may use a different slope, and even a different integer. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {m : ℕ} {s : ℝ}

variable {d : ℕ} {X : ℕ → ℝ} {f : ℝ → ℝ} {M z : ℝ}

lemma elem_short (w : ℕ → ℝ) (s : Finset ℕ) (a : s.card < p) : elem w p s = 0 := by
  induction p generalizing s with
  | zero => omega
  | succ p ih =>
    rw [elem,sum_eq_zero,zero_div]
    intro i hi
    rw [ih _ (by rw [card_erase_of_mem hi]; have : 0 < s.card := card_pos.mpr ⟨i,hi⟩; omega),
      mul_zero]

lemma constant_vanish (hd : d ≤ r) : coefficient (fun _ => (d:ℝ)) (r+1) = 0 := by
  have e : (fun _ : ℕ => (d:ℝ)) = power (fun _ => 1) (range d) := by
    funext i
    simp [power]
  rw [e,finite_newton,elem_short _ _ (by rw [card_range]; omega)]

def factor (r : ℕ) := (2*degree r)^(r+1) * (2*degree r+2)^r

lemma factor_pos (r : ℕ) : 0 < factor r := by unfold factor degree; positivity

lemma close_integer (hr : 0 < d) (hd : d ≤ r) (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (small : factor r * ε < 1) (P : ℕ → ℝ)
    (a : ∀ m : ℕ, 0 < m → m ≤ r+1 → |P m - (d:ℝ)| ≤ ε)
    {w : ℕ → ℝ} (h : UnitList w) (hz : 0 < z)
    (eq : ∀ m : ℕ, 0 < m → P m = z^m * moments w m) :
    u w (r+1) ≤ factor r * ε := by
  have t : (1:ℝ) ≤ d := by exact_mod_cast hr
  have v : (d:ℝ) ≤ r := by exact_mod_cast hd
  have b (m : ℕ) (i : 0 < m) (j : m ≤ r+1) :
      |P m| ≤ degree r ∧ |(d:ℝ)| ≤ degree r ∧ |P m-d| ≤ ε := by
    have q := a m i j
    unfold degree
    rw [abs_le,abs_le]
    have u := abs_le.mp q
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,q⟩
  have l := coefficient_error (P := P) (Q := fun _ => d) (zero_le_one.trans (degree_one r)) r b
  rw [constant_vanish hd,sub_zero,coefficient_agree (Q := fun m => z^m * moments w m)
    _ (fun m i _ => eq m i),scale_input] at l
  have q : 1 ≤ 2*z*mass w := by
    have g := (abs_le.mp (a 1 one_pos (by omega))).1
    rw [eq 1 one_pos,pow_one,show moments w 1 = mass w by simp [moments,mass]] at g
    linarith
  have g := one_pos.trans_le (degree_one r)
  refine (unscale h (by omega : 0 < r+1) (mul_nonneg (factor_pos _).le he) small ?_).2
  apply le_of_mul_le_mul_left _ (pow_pos hz (r+1))
  rw [← degree_cast]
  refine ((le_abs_self _).trans l).trans ?_
  have c := one_le_pow₀ q (n := r+1)
  refine (le_mul_of_one_le_left (mul_nonneg (pow_nonneg (by positivity) r) he) c).trans ?_
  unfold factor
  rw [div_pow,mul_pow,mul_pow,mul_pow]
  field_simp
  exact le_of_eq (by ring)

theorem fit_value (a : HeatList f X) (ht : 0 < t) (hr : 0 < d) (hd : d ≤ r)
    (he : 0 ≤ ε) (hs : ε ≤ 1/2) (small : factor r * ε < 1)
    (h : ∀ m : ℕ, 0 < m → m ≤ r+1 → |exp (f (m*t)-m*z) - (d:ℝ)| ≤ ε) :
    u (thermal X t) (r+1) ≤ factor r * ε := by
  refine close_integer hr hd he hs small (fun m : ℕ => exp (f (m*t)-m*z)) h
    (thermal_list a ht) (div_pos (rpow_pos_of_pos a.top t) (exp_pos z)) ?_
  intro m hm
  rw [moments_eq a ht hm,exp_sub,exp_nat_mul,div_pow]
  have e := rpow_pos_of_pos a.top t
  field_simp

theorem test_from_fit (hr : 0 < r) (ht : 0 < t) (hm : 0 < M)
    (he : 0 ≤ ε) (hs : ε ≤ 1/2) (e : factor r * ε ≤ allowance r M t)
    (h : ∀ x ∈ Set.Icc 1 (2*degree r), ∀ y ∈ Set.Icc 1 (2*degree r),
      ∃ (d : ℕ) (z : ℝ), 0 < d ∧ d ≤ r ∧
        ∀ m : ℕ, 0 < m → m ≤ r+1 →
          |exp (F (m*t) (x*t) (y*t) - m*z) - (d:ℝ)| ≤ ε) :
    startTest F r t M := by
  have small : factor r * ε < 1 := by
    have b := (allowance_pos r M t).le
    have u := le_mul_of_one_le_left b (cost_one r)
    have v := le_mul_of_one_le_left (b.trans u) (cost_one r)
    exact (((e.trans u).trans v).trans_lt (allowance_small hr hm ht))
  intro x hx y hy X hX
  obtain ⟨d,z,p,q,l⟩ := h x hx y hy
  exact (fit_value hX ht p q he hs small l).trans e

end Exterior
end YMCS.Five
end
