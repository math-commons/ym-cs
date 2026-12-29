import ExteriorElementary
/-! Countable ground-normalized lists, with zero padding and multiplicities. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {w : ℕ → ℝ} {s : Finset ℕ} {i m : ℕ}

def moments (w : ℕ → ℝ) (j : ℕ) := ∑' i, w i ^ j
def u (w : ℕ → ℝ) (p : ℕ) := coefficient (moments w) p
def mass (w : ℕ → ℝ) := ∑' i, w i

structure UnitList (w : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  first : w 0 = 1
  order : Antitone w
  sum : Summable w

lemma at_most (h : UnitList w) (i : ℕ) : w i ≤ 1 :=
  (h.order (Nat.zero_le i)).trans_eq h.first

lemma mass_one (h : UnitList w) : 1 ≤ mass w :=
  h.first.symm.trans_le (h.sum.le_tsum 0 (fun i _ => h.nn i))

lemma powers_sum (h : UnitList w) (hm : 0 < m) : Summable (fun i => w i ^ m) :=
  Summable.of_nonneg_of_le (fun i => pow_nonneg (h.nn i) m)
    (fun i => pow_le_of_le_one (h.nn i) (at_most h i) hm.ne') h.sum

lemma square_list (h : UnitList w) : UnitList (fun i => w i ^ 2) :=
  ⟨fun i => sq_nonneg _,by rw [h.first,one_pow],
    fun i _ d => pow_le_pow_left₀ (h.nn _) (h.order d) _,powers_sum h (by decide)⟩

lemma newton_limit (h : UnitList w) (p m : ℕ) (hm : 0 < m) :
    Tendsto (fun n => newton (power w (range n)) p m) atTop (𝓝 (newton (moments w) p m)) := by
  induction p generalizing m with
  | zero => exact (powers_sum h hm).hasSum.tendsto_sum_nat
  | succ p ih =>
    simp only [newton]
    exact ((powers_sum h hm).hasSum.tendsto_sum_nat.mul
      ((ih 1 one_pos).div_const _)).sub (ih (m+1) (by omega))

theorem u_limit (h : UnitList w) (p : ℕ) :
    Tendsto (fun n => elem w p (range n)) atTop (𝓝 (u w p)) := by
  simp_rw [← finite_newton]
  cases p with
  | zero => exact tendsto_const_nhds
  | succ p => exact (newton_limit h p 1 one_pos).div_const _

lemma elem_le (h : UnitList w) (p n : ℕ) : elem w p (range n) ≤ u w p :=
  ge_of_tendsto (u_limit h p) ((eventually_ge_atTop n).mono fun _ k => growing h.nn p k)

theorem u_nn (h : UnitList w) (p : ℕ) : 0 ≤ u w p :=
  (elem_nn h.nn p _).trans (elem_le h p p)

theorem u_square (h : UnitList w) (p : ℕ) :
    u (fun i => w i ^ 2) p ≤ (u w p)^2 :=
  le_of_tendsto_of_tendsto' (u_limit (square_list h) p) ((u_limit h p).pow 2)
    (fun n => elem_square h.nn (range n) p)

theorem u_tail_power (h : UnitList w) (r : ℕ) :
    (∑' i, w (i+r) ^ (r+1)) ≤ u w (r+1) := by
  have v := (summable_nat_add_iff r).mpr (powers_sum h (show 0 < r+1 by omega))
  exact le_of_tendsto' v.hasSum.tendsto_sum_nat fun n =>
    (finite_tail_power h.nn h.order r n).trans (elem_le h _ _)

theorem u_top (h : UnitList w) (r : ℕ) : w r ^ r ≤ u w (r+1) := by
  refine le_trans ?_ ((starts h.nn (r+1)).trans (elem_le h _ _))
  rw [prod_range_succ',h.first,mul_one]
  have e : w r ^ r = ∏ _ ∈ range r, w r := by simp
  rw [e]
  exact prod_le_prod (fun _ _ => h.nn _) fun i hi => h.order (mem_range.mp hi)

end Exterior
end YMCS.Five
end
