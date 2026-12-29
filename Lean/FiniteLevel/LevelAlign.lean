import LevelUnion
/-!
# An unbounded sequence of levels with the thermal height divisible by sixteen
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


def choice (A δ : ℝ) (j : ℕ) := ⌊exp (16*δ/A * j)⌋₊

theorem choose_large (ha : 0 < A) (hd : 0 < δ) :
    Tendsto (choice A δ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by positivity : 0 < 16*δ/A)))

theorem lower_log {x c : ℝ} (h : 0 < c)
    (w : log (1/c) + c ≤ x) : x - c < log (⌊exp x⌋₊:ℝ) := by
  have u : 1/c ≤ exp (x-c) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp]
    linarith only [w]
  have a := (div_le_iff₀ h).mp u
  have v : exp (x-c) * (c+1) ≤ exp x := by
    apply (mul_le_mul_of_nonneg_left (add_one_le_exp c) (exp_pos _).le).trans_eq
    rw [← exp_add,sub_add_cancel]
  have b : exp (x-c) < (⌊exp x⌋₊:ℝ) := by
    linarith only [a,v,Nat.lt_floor_add_one (exp x)]
  exact (lt_log_iff_exp_lt ((exp_pos _).trans b)).mpr b

theorem exact_height (ha : 0 < A) (hd : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, height A δ (choice A δ j) = 16*j := by
  have t : Tendsto (fun j : ℕ => 16*δ/A * j) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [t.eventually (eventually_ge_atTop (log (1/(2*δ/A)) + 2*δ/A)),
    (choose_large ha hd).eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with j h p q
  have x : 16*δ/A*j - 2*δ/A < log (choice A δ j:ℝ) :=
    lower_log (by positivity) h
  have b : log (choice A δ j:ℝ) ≤ 16*δ/A*j :=
    (log_le_iff_le_exp (Nat.cast_pos.mpr p)).mpr (Nat.floor_le (exp_pos _).le)
  have y : ⌈u A (choice A δ j) / (2*δ)⌉₊ = 8*j := by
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

theorem aligned (ha : 0 < A) (hd : 0 < δ) :
    ∃ᶠ k : ℕ in atTop, 16 ∣ height A δ k := by
  rw [frequently_atTop]
  intro n
  obtain ⟨j,h,e⟩ := (((choose_large ha hd).eventually (eventually_ge_atTop n)).and
    (exact_height ha hd)).exists
  exact ⟨_,h,j,e⟩

#print axioms choose_large
#print axioms lower_log
#print axioms exact_height
#print axioms aligned

end YMCS.Level
