import LevelCapRange
/-!
# Aligning the thermal height and the parity of one fixed level
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


def roundEven (A δ : ℝ) (j : ℕ) := 2 * ⌊exp (16*δ/A * j)/2⌋₊

theorem even_large (ha : 0 < A) (hd : 0 < δ) :
    Tendsto (roundEven A δ) atTop atTop := by
  have f : Tendsto (fun j : ℕ => exp (16*δ/A * j)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  exact tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    (tendsto_nat_floor_atTop.comp (f.atTop_div_const (by norm_num : (0:ℝ) < 2)))

theorem round_lower {x c : ℝ} (h : 0 < c)
    (w : log (2/c) + c ≤ x) : x - c < log (2*(⌊exp x/2⌋₊:ℝ)) := by
  have u : 2/c ≤ exp (x-c) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp]
    linarith only [w]
  have a := (div_le_iff₀ h).mp u
  have v : exp (x-c) * (c+1) ≤ exp x := by
    apply (mul_le_mul_of_nonneg_left (add_one_le_exp c) (exp_pos _).le).trans_eq
    rw [← exp_add,sub_add_cancel]
  have b : exp (x-c) < (2*(⌊exp x/2⌋₊:ℝ)) := by
    linarith only [a,v,Nat.lt_floor_add_one (exp x/2)]
  exact (lt_log_iff_exp_lt ((exp_pos _).trans b)).mpr b

theorem exact_even_height (ha : 0 < A) (hd : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, height A δ (roundEven A δ j) = 16*j := by
  have t : Tendsto (fun j : ℕ => 16*δ/A * j) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [t.eventually (eventually_ge_atTop (log (2/(2*δ/A)) + 2*δ/A)),
    (even_large ha hd).eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with j h p q
  have x : 16*δ/A*j - 2*δ/A < log (roundEven A δ j:ℝ) :=
    by simpa only [roundEven,Nat.cast_mul,Nat.cast_ofNat] using round_lower (by positivity) h
  have b : log (roundEven A δ j:ℝ) ≤ 16*δ/A*j := by
    apply (log_le_iff_le_exp (Nat.cast_pos.mpr p)).mpr
    simp only [roundEven,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [Nat.floor_le (show 0 ≤ exp (16*δ/A*j)/2 by positivity)]
  have y : ⌈u A (roundEven A δ j) / (2*δ)⌉₊ = 8*j := by
    rw [Nat.ceil_eq_iff (by omega),Nat.cast_sub (by omega)]
    unfold u
    push_cast
    constructor
    · apply (lt_div_iff₀ (by positivity : 0 < 2*δ)).mpr
      field_simp at x
      linarith only [x]
    apply (div_le_iff₀ (by positivity : 0 < 2*δ)).mpr
    field_simp at b
    linarith only [b]
  unfold height
  rw [y]
  ring

theorem aligned_even (ha : 0 < A) (hd : 0 < δ) :
    ∃ᶠ k : ℕ in atTop, Even k ∧ 16 ∣ height A δ k := by
  rw [frequently_atTop]
  intro n
  obtain ⟨j,h,e⟩ := (((even_large ha hd).eventually (eventually_ge_atTop n)).and
    (exact_even_height ha hd)).exists
  exact ⟨_,h,even_two.mul_right _,j,e⟩

#print axioms even_large
#print axioms round_lower
#print axioms exact_even_height
#print axioms aligned_even

end YMCS.Level
