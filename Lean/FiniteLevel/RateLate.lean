import RateExit
/-!
# The final change of order costs no asymptotic decay rate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
lemma vanishes (K : ℝ) (p : 0 < μ) : Tendsto (profile K μ) atTop (𝓝 0) := by
  have a := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop p)
  unfold profile
  simpa only [Function.comp_def,id_eq,sub_eq_add_neg,exp_add,mul_zero] using
    (a.const_mul (exp (-K)))

lemma late_room (K : ℝ) (p : 0 < μ) (i : 1 < a) :
    ∀ᶠ y in atTop, Room a 3 (1/8) (profile K μ y) := by
  have e := sub_pos.mpr i
  have u := (vanishes K p).const_mul ((3:ℝ)^2)
  have v := u.rpow_const (.inr e.le)
  rw [mul_zero] at u v
  rw [zero_rpow e.ne'] at v
  filter_upwards [u.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    v.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with y g h
  exact ⟨(exp_pos _).le,le_rfl,g.le,h.le⟩

lemma late_start (K : ℝ) (p : 0 < μ) (k : α < μ) :
    ∀ᶠ y in atTop, 18 * profile K μ y ≤ 1/14 ∧
      18 * profile K μ y ≤ 32/441 * exp (-α*y) := by
  have u := vanishes K p
  have v := vanishes K (sub_pos.mpr k)
  filter_upwards [u.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/(18*14))),
    v.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 32/(18*441)))] with y b d
  refine ⟨by linarith only [b],?_⟩
  rw [show profile K μ y = profile K (μ-α) y * exp (-α*y) by
    unfold profile; rw [← exp_add]; ring_nf,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [d]) (exp_pos _).le

#print axioms vanishes
#print axioms late_room
#print axioms late_start
end YMCS.Marked.FiniteLevel.Rectangle.Quant
