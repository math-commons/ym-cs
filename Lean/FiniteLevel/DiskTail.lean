import DiskCauchy
/-!
# A small initial segment of the Taylor series
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

variable {g : ℂ → ℂ}

theorem Regular.remainder (a : Regular g) (i : 0 ≤ x) (j : x < 1) (n : ℕ) :
    ‖g x - ∑ m ∈ range n, (x:ℂ)^m * series g m‖ ≤ x^n/(1-x) := by
  have q : ‖(x:ℂ)‖ = x := by simp [abs_of_nonneg i]
  have b := a.expansion (q.trans_lt j)
  have h := b.summable.sum_add_tsum_nat_add n
  rw [b.tsum_eq] at h
  rw [← h,add_sub_cancel_left]
  have e := (summable_geometric_of_lt_one i j).mul_right (x^n)
  have v (m : ℕ) : ‖(x:ℂ)^(m+n) * series g (m+n)‖ ≤ x^m*x^n := by
    rw [norm_mul,norm_pow,q,← pow_add]
    exact mul_le_of_le_one_right (by positivity) (a.cap_coeff _)
  have d := e.of_nonneg_of_le (fun m => norm_nonneg _) v
  refine (norm_tsum_le_tsum_norm d).trans ((d.tsum_le_tsum v e).trans_eq ?_)
  rw [tsum_mul_right,tsum_geometric_of_lt_one i j,div_eq_mul_inv,mul_comm]

def Small (g : ℂ → ℂ) (n : ℕ) (b : ℝ) := ∀ i < n, ‖series g i‖ ≤ b

theorem Small.initial (a : Small g n b) (i : 0 ≤ x) (j : x ≤ 1) :
    ‖∑ m ∈ range n, (x:ℂ)^m * series g m‖ ≤ n*b := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ range n, b := by
      refine sum_le_sum fun m u => ?_
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg i]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ i j)).trans
        (a m (mem_range.mp u))
    _ = _ := by simp

lemma Regular.test (a : Regular g) (u : Small g n b) (i : 0 ≤ x) (j : x < 1) :
    ‖g x‖ ≤ n*b + x^n/(1-x) := by
  have d := a.remainder i j n
  have v := norm_le_norm_sub_add (g x) (∑ m ∈ range n, (x:ℂ)^m * series g m)
  exact v.trans ((add_le_add d (u.initial i j.le)).trans_eq (add_comm _ _))

theorem Regular.next (a : Regular g) (u : Small g n b) (i : 0 ≤ x) (j : x < 1) :
    x^n*‖series g n‖ ≤ ‖g x‖ + n*b + x^(n+1)/(1-x) := by
  let v := ∑ m ∈ range n, (x:ℂ)^m * series g m
  have d := a.remainder i j (n+1)
  rw [sum_range_succ,← sub_sub] at d
  rw [← show ‖(x:ℂ)‖ = x from by simp [abs_of_nonneg i],← norm_pow,← norm_mul]
  have e := norm_sub_le (g x - v) (g x - v - (x:ℂ)^n * series g n)
  rw [sub_sub_cancel] at e
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg i]
  exact e.trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add le_rfl (u.initial i j.le))) d)

#print axioms Regular.remainder
#print axioms Small.initial
#print axioms Regular.test
#print axioms Regular.next

end YMCS.Marked.FiniteLevel.ThinDisk
