import PeriodDense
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

lemma matched (l : ℕ+) (e : j ≤ n) (M : Shape) (a : Axis) :
    ((inputGrid l (n-j) M a).val:ℝ)/(l.val:ℝ)^n = (M a).val/(l.val:ℝ)^j := by
  rw [input_size,Nat.cast_mul,Nat.cast_pow,div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_comm ((l.val:ℝ)^(n-j)),mul_assoc,← pow_add,Nat.sub_add_cancel e]

lemma RatioLimit.lower (hl : 2 ≤ l.val) (b : Tendsto D G atTop)
    (z : RatioLimit l D U G P) (y : ∀ a, 2 < P a) {δ : ℝ} (q : 0 < δ) :
    ∃ j M, ∀ᶠ i in G, Between (l.val^(D i)) δ (inputGrid l (D i-j) M) (U i) := by
  obtain ⟨j,v⟩ := (eventually_all.mpr (fun a => undershoot hl q (y a))).exists
  choose M m using v
  refine ⟨j,M,eventually_all.mpr ?_⟩
  intro a
  obtain ⟨f,h,k⟩ := m a
  filter_upwards [b.eventually (eventually_ge_atTop j),
    (z a).eventually (lt_mem_nhds h),(z a).eventually (gt_mem_nhds k)]
    with i e l₀ r
  rw [← matched l e M a] at f l₀ r
  have t : 0 < (l.val:ℝ)^D i := by positivity
  rw [lt_div_iff₀ t] at f
  rw [div_lt_div_iff_of_pos_right t] at l₀
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right t] at r
  exact ⟨by exact_mod_cast f.le,by exact_mod_cast l₀.le,r.le⟩

lemma RatioLimit.space (hl : 2 ≤ l.val) (a : ∀ j, 0 < P j) :
    ∃ h : ℕ, ∀ j, 2 < P j*(l.val:ℝ)^h := by
  have g := tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < l.val by exact_mod_cast (show 1 < l.val by omega))
  exact (eventually_all.mpr (fun j => (g.const_mul_atTop (a j)).eventually
    (eventually_gt_atTop 2))).exists

end
end YMCS.Torus.ShortTrace
