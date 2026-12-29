import PackWindow
/-!
# A compressed bootstrap reaches the existing expanding-window threshold
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

def reserve (r n : ℕ) : ℝ := ((1:ℝ)/2)^(2^n : ℕ) / charge r ^ 4

lemma reserve_pos (r n : ℕ) : 0 < reserve r n := by
  have a := charge_pos r
  unfold reserve
  positivity

lemma reserve_small (r n : ℕ) {j : ℕ} (h : j ≤ 4) : charge r ^ j * reserve r n < 1 := by
  have a := charge_pos r
  unfold reserve
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  exact (mul_lt_of_lt_one_right (pow_pos a _) (pow_lt_one₀ (by norm_num)
    (by norm_num) (by positivity))).trans_le (pow_le_pow_right₀ (charge_one r) h)

lemma reserve_succ (r n : ℕ) :
    reserve r (n+1) = (charge r ^ 2 * reserve r n)^2 := by
  have d := charge_pos r
  unfold reserve
  rw [pow_succ (2:ℕ),pow_mul]
  field_simp

lemma reserve_entry (r : ℕ) : ∃ N : ℕ, reserve r N ≤ fuel r 0 := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
    (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  have v : Tendsto (reserve r) atTop (𝓝 0) := by
    unfold reserve
    simpa only [Function.comp_apply,zero_div] using t.div_const (charge r ^ 4)
  obtain ⟨N,d⟩ := (v.eventually (gt_mem_nhds (fuel_pos r 0))).exists
  exact ⟨N,d.le⟩

variable (S : Spectrum F)

theorem advance (hr : 0 < r) (ht : 0 < t) (n : ℕ)
    (h : S.test r t (reserve r n)) : S.test r (2*t) (reserve r (n+1)) := by
  intro x hx y hy
  have i : 2*x ∈ Set.Icc 1 (4*degree r) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have j : 2*y ∈ Set.Icc 1 (4*degree r) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have v := enlarge S hr ht (reserve_pos _ _).le (by rw [← mul_assoc,← sq]; exact reserve_small r n (by decide)) h i j
  have e := S.heat _ _ (mul_pos (one_pos.trans_le i.1) ht)
    (mul_pos (one_pos.trans_le j.1) ht)
  rw [reserve_succ,sq (charge r),mul_assoc (charge r),Spectrum.value,show x*(2*t) = 2*x*t by ring,show y*(2*t) = 2*y*t by ring]
  exact (thermal_double e ht _).trans (pow_le_pow_left₀
    (u_nn (thermal_list e ht) _) v _)


theorem iterate (hr : 0 < r) (h : S.test r 1 (reserve r 0)) (n : ℕ) :
    S.test r (2^n) (reserve r n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ']
    exact advance S hr (by positivity) n ih

#print axioms reserve_pos
#print axioms reserve_small
#print axioms reserve_succ
#print axioms reserve_entry
#print axioms advance
#print axioms iterate
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
