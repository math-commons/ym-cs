import ExteriorPanel
/-! Controlled truncation on the crossed cut. Only the first r states
of each of r+1 time multiples are used. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {m : ℕ} {s : ℝ}

def degree (r : ℕ) : ℝ := (r:ℝ)+1

lemma degree_one (r : ℕ) : 1 ≤ degree r := by unfold degree; simp

lemma degree_cast (r : ℕ) : degree r = ↑(r+1:ℕ) := by simp [degree]

namespace Panel
variable (v : Panel)

def nodes (r m : ℕ) (j : Fin r) := if m=0 then 0 else v.root m j

lemma root_nn (hm : 0 < m) (i : ℕ) : 0 ≤ v.root m i :=
  div_nonneg ((v.col m (by exact_mod_cast hm)).1 _) (pow_nonneg v.pos.le m)

lemma dominated (hm : 0 < m) (i : ℕ) : v.root m i ≤ thermal (v.D m) 1 i := by
  have q := v.col m (by exact_mod_cast hm)
  have d := (div_le_one (pow_pos v.pos m)).mp (v.root_max hm)
  rw [thermal,rpow_one,rpow_one]
  exact div_le_div_of_nonneg_left (q.1 i) q.top d

lemma roots (hm : 0 < m) (i : ℕ) : v.root m i ≤ 1 :=
  (v.dominated hm i).trans (at_most (thermal_list (v.col m (by exact_mod_cast hm)) one_pos) i)

lemma nodes_ok (r m : ℕ) (j : Fin r) : v.nodes r m j ∈ Set.Icc (0:ℝ) 1 := by
  unfold nodes
  split
  · exact ⟨le_rfl,zero_le_one⟩
  next h => exact ⟨v.root_nn (by omega) _,v.roots (by omega) _⟩

lemma truncate (hs : degree r ≤ s) (hm : 0 < m) (he : ε ≤ 1)
    (h : u (thermal (v.D m) 1) (r+1) ≤ ε) :
    |v.val s m| ≤ degree r ∧ |∑ j, v.nodes r m j ^ s| ≤ degree r ∧
      |v.val s m - ∑ j, v.nodes r m j ^ s| ≤ ε := by
  have a := thermal_list (v.col m (by exact_mod_cast hm)) one_pos
  have l := (degree_one r).trans hs
  have b := v.root_sum hm (one_pos.trans_le l)
  have d (i : ℕ) : 0 ≤ v.root m i ^ s := rpow_nonneg (v.root_nn hm _) _
  have k (i : ℕ) : v.root m i ^ s ≤ thermal (v.D m) 1 i :=
    (rpow_le_rpow_of_exponent_ge' (v.root_nn hm i) (v.roots hm i) zero_le_one l).trans
      (by rw [rpow_one]; exact v.dominated hm i)
  have f := hasSum_le k b a.sum.hasSum
  have upper : v.val s m ≤ degree r := by
    rw [degree_cast]
    exact f.trans (mass_le a (by omega : 0 < r+1) (h.trans he))
  have z := b.summable.sum_add_tsum_nat_add r
  rw [b.tsum_eq] at z
  have eq : (∑ j, v.nodes r m j ^ s) = ∑ j ∈ range r, v.root m j ^ s := by
    simp only [nodes,if_neg hm.ne']
    rw [← Fin.sum_univ_eq_sum_range]
  rw [eq]
  have u₀ : 0 ≤ ∑ j ∈ range r, v.root m j ^ s := sum_nonneg fun i _ => d i
  have t₀ : 0 ≤ ∑' j, v.root m (j+r) ^ s := tsum_nonneg fun i => d _
  have y : v.val s m - ∑ j ∈ range r, v.root m j ^ s = ∑' j, v.root m (j+r)^s := by
    linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ v.val s m),abs_of_nonneg u₀,y,abs_of_nonneg t₀]
  refine ⟨upper,by linarith,?_⟩
  have w := (summable_nat_add_iff r).mpr b.summable
  have p := (summable_nat_add_iff r).mpr (powers_sum a (show 0 < r+1 by omega))
  refine le_trans (w.tsum_le_tsum (fun j => ?_) p) ((u_tail_power a r).trans h)
  rw [degree_cast] at hs
  have c := rpow_le_rpow_of_exponent_ge' (v.root_nn hm (j+r)) (v.roots hm (j+r))
    (by positivity) hs
  rw [rpow_natCast] at c
  exact c.trans (pow_le_pow_left₀ (v.root_nn hm _) (v.dominated hm _) _)

end Panel

end Exterior
end YMCS.Five
end
