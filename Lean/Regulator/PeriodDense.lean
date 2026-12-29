import PeriodPrice
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

open Bridge.Chart
open Vacuum.Forest (count)
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Slice.Continuation.Combined.Axial ( input_count input_size)
variable {l : ℕ+} {B V : ℝ} {β c : ι → ℝ} {K : ℤ}
  {M : Shape} {D : ι → ℕ} {h : ℕ} {w : ι → Shape → ℝ}

open Vacuum.Slice.Continuation.Combined.Axial (input_full input_half input_ratio doubled halved)
variable {U : ι → Shape} {P : Axis → ℝ}

theorem undershoot (hl : 2 ≤ l.val) {δ : ℝ} (u : 0 < δ) (p : 2 < x) :
    ∀ᶠ h : ℕ in atTop, ∃ k : ℕ+, 2 < k.val/(l.val:ℝ)^h ∧ k.val/(l.val:ℝ)^h < x ∧
      x < (1+δ)*(k.val/(l.val:ℝ)^h) := by
  let y := max 2 (x/(1+δ))
  have t : y < x := max_lt p (div_lt_self (by linarith) (by linarith))
  have s : 0 < y := (by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _)
  have b := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < l.val by exact_mod_cast (show 1 < l.val by omega))).const_mul_atTop
      (sub_pos.mpr t)
  filter_upwards [b.eventually (eventually_gt_atTop 1)] with j h
  let k : ℕ+ := ⟨⌊y*(l.val:ℝ)^j⌋₊ + 1,by omega⟩
  have kk : k.val = ⌊y*(l.val:ℝ)^j⌋₊ + 1 := rfl
  have e : y < k.val/(l.val:ℝ)^j := by
    rw [lt_div_iff₀ (by positivity)]
    simpa only [kk,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (y*(l.val:ℝ)^j)
  refine ⟨k,lt_of_le_of_lt (le_max_left _ _) e,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    simp only [kk,Nat.cast_add,Nat.cast_one]
    linarith only [h,Nat.floor_le (by positivity : 0 ≤ y*(l.val:ℝ)^j)]
  have v := (le_max_right _ _).trans_lt e
  rwa [div_lt_iff₀' (by positivity : 0 < 1+δ)] at v

def RatioLimit (l : ℕ+) (D : ι → ℕ) (U : ι → Shape) (G : Filter ι) (P : Axis → ℝ) :=
  ∀ a, Tendsto (fun i => ((U i a).val:ℝ)/(l.val:ℝ)^(D i)) G (𝓝 (P a))

lemma RatioLimit.zoom (p : RatioLimit l D U G P) (b : Tendsto D G atTop) (h : ℕ) :
    RatioLimit l (fun i => D i-h) U G (fun a => P a*(l.val:ℝ)^h) := by
  intro a
  refine ((p a).mul_const _).congr' ?_
  filter_upwards [b.eventually (eventually_ge_atTop h)] with i t
  rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity),mul_assoc,
    ← pow_add,Nat.add_sub_of_le t]

end
end YMCS.Torus.ShortTrace
