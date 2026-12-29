import CornerGrowth
/-!
# Recover a subinteger trace allowance from one exterior coefficient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Bridge
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

lemma elementary (e : 0 ≤ ε) (h : ε ≤ 1) (u : UnitList w)
    (S : Finset ℕ) (p : ℕ) (z : (p:ℝ)-1+ε ≤ ∑ i ∈ S, w i) :
    ε^p ≤ elem w p S := by
  induction p generalizing S with
  | zero => simp [elem]
  | succ p ih =>
    have v (i : ℕ) (hi : i ∈ S) : ε^p ≤ elem w p (S.erase i) := by
      apply ih
      push_cast at z
      linarith only [z,at_most u i,add_sum_erase S w hi]
    rw [elem,le_div_iff₀ (by positivity)]
    refine le_trans ?_ (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (v i hi) (u.nn i))
    rw [← sum_mul,pow_succ]
    push_cast at z ⊢
    have g : ((p:ℝ)+1)*ε ≤ ∑ i ∈ S, w i := by
      nlinarith only [z,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) p)]
    linarith only [mul_le_mul_of_nonneg_right g (pow_nonneg e p)]

lemma sharpen (e : 0 ≤ ε) (h : ε ≤ 1) (v : UnitList w)
    (z : u w (r+1) < ε^(r+1)) : mass w ≤ (r:ℝ)+ε := by
  by_contra! y
  have a : Tendsto (fun n => ∑ i ∈ range n, w i) atTop (𝓝 (mass w)) :=
    v.sum.hasSum.tendsto_sum_nat
  obtain ⟨n,t⟩ := (a.eventually (lt_mem_nhds y)).exists
  apply z.not_ge
  refine (elementary e h v _ _ ?_).trans (elem_le v _ n)
  simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using t.le

#print axioms elementary
#print axioms sharpen
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
