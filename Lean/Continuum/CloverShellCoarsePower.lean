import CloverShellCoarseFirst
/-! An explicit common lattice block of any prescribed power strictly below the cutoff scale. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def powerStride (θ : ℝ) (q : Mesh 1) := max 1 ⌊q.a ^ (-θ)⌋₊

lemma powerStride_bound {θ : ℝ} (a : 0 ≤ θ) (q : Mesh 1) (u : q.a ≤ 1) :
    q.a * powerStride θ q ≤ q.a ^ (1-θ) := by
  rw [sub_eq_add_neg,Real.rpow_add q.pos,Real.rpow_one,powerStride,Nat.cast_max,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (max_le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos q.pos u (by linarith))
    (Nat.floor_le (Real.rpow_pos_of_pos q.pos _).le)) q.pos.le

theorem power_scale (L : Period) {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) (n h : ℕ)
    (w : (n:ℝ) < (1-θ)*h) : SparseScale L (powerStride θ) n h := by
  have t := (spacing L).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  refine ⟨fun q => lt_of_lt_of_le one_pos (le_max_left _ _),⟨le_rfl,?_⟩,?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun q => mul_nonneg q.pos.le (by positivity))
      ?_ ((spacing L).rpow_const_nhds_zero (sub_pos.mpr b))
    exact t.mono fun q u => powerStride_bound a q (le_of_lt u)
  refine squeeze_zero' (Eventually.of_forall fun q => by have := q.pos; positivity)
    ?_ ((spacing L).rpow_const_nhds_zero (sub_pos.mpr w))
  filter_upwards [t] with q u
  rw [Real.rpow_sub_natCast q.pos.ne',Real.rpow_mul_natCast q.pos.le]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg q.pos.le (by positivity))
    (powerStride_bound a q (le_of_lt u)) h) (pow_nonneg q.pos.le _)
end Unpaired

end YMCS.Marked.Shell
end
