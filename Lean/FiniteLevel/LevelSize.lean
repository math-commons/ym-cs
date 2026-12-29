import SignalLevel
/-!
# Rounding the terminal period in a fixed positive band
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


def u (A : ℝ) (k : ℕ) := A * log (k:ℝ)
def height (A δ : ℝ) (k : ℕ) : ℕ := 2 * ⌈u A k / (2 * δ)⌉₊
def ratio (A δ : ℝ) (k : ℕ) := u A k / height A δ k

theorem height_even (A δ : ℝ) (k : ℕ) : Even (height A δ k) :=
  even_two.mul_right _

theorem round (hd : 0 < δ) (hk : 2 * δ ≤ u A k) :
    2 ≤ height A δ k ∧ δ/2 ≤ ratio A δ k ∧ ratio A δ k ≤ δ ∧
    (height A δ k:ℝ) ≤ 2 * u A k / δ := by
  have d : 0 < 2*δ := by positivity
  have a : 1 ≤ u A k/(2*δ) := (one_le_div d).mpr hk
  have b : u A k/(2*δ) ≤ (⌈u A k/(2*δ)⌉₊:ℝ) := Nat.le_ceil _
  have c := Nat.ceil_lt_add_one (zero_le_one.trans a)
  have m : 2 ≤ (height A δ k:ℝ) := by
    unfold height
    push_cast
    linarith only [a,b]
  have v : 0 < (height A δ k:ℝ) := by linarith only [m]
  have p : u A k ≤ (height A δ k:ℝ) * δ := by
    unfold height
    push_cast
    linarith only [(div_le_iff₀ d).mp b]
  have q : (height A δ k:ℝ) * δ ≤ 2*u A k := by
    unfold height
    push_cast
    have z : ((⌈u A k/(2*δ)⌉₊:ℝ)-1)*(2*δ) ≤ u A k :=
      (le_div_iff₀ d).mp (by linarith only [c])
    linarith only [z,hk]
  exact ⟨by exact_mod_cast m,(le_div_iff₀ v).mpr (by linarith only [q]),
    (div_le_iff₀ v).mpr (by linarith only [p]),(le_div_iff₀ hd).mpr q⟩

theorem room {c : ℝ} (a : 0 < c) :
    ∀ᶠ k : ℕ in atTop, (c*log (k:ℝ))^3 ≤ k := by
  have f := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).pow
    (by decide : 0 < (3:ℕ))).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [f.bound (by positivity : (0:ℝ) < 1/c^3)] with k t
  simp only [Function.comp_apply, Real.norm_eq_abs] at t
  have x : 0 ≤ (k:ℝ) := by positivity
  rw [← Real.rpow_mul_natCast x,show (1:ℝ)/3*(↑(3:ℕ):ℝ)=1 by norm_num,
    Real.rpow_one,abs_of_nonneg x,one_div,inv_mul_eq_div] at t
  rw [mul_pow,mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < c^3)).mp ((le_abs_self _).trans t)

theorem large (ha : 0 < A) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 2 * δ ≤ u A k ∧ (height A δ k:ℝ)^3 ≤ k := by
  have z : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [z.eventually (eventually_ge_atTop (2*δ/A)),room
    (by positivity : (0:ℝ)<2*A/δ)] with k h w
  have t : 2*δ ≤ u A k := (div_le_iff₀' ha).mp h
  have v := (round hd t).2.2.2
  rw [show 2*A/δ*log (k:ℝ)=2*u A k/δ by unfold u; ring] at w
  exact ⟨t,(pow_le_pow_left₀ (by positivity) v 3).trans w⟩

#print axioms height_even
#print axioms round
#print axioms room
#print axioms large

end YMCS.Level
