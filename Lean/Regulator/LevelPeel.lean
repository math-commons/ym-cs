import LevelWeight
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

def rest (X : ℕ → ℝ) (j : ℕ) (t : ℝ) := ∑' m : ℕ, X (m+j) ^ t

lemma HeatList.rest_sum (h : HeatList f X) (j : ℕ) (p : 0 < t) :
    Summable (fun m => X (m+j) ^ t) :=
  (summable_nat_add_iff j).mpr (h.2.2 t p).summable

lemma HeatList.sides (h : HeatList f X) (j : ℕ) (p : 0 < t) :
    (∑ m ∈ range j, X m ^ t) + rest X j t = exp (f t) := by
  have a := h.2.2 _ p
  rw [← a.tsum_eq,← a.summable.sum_add_tsum_nat_add j]
  rfl

lemma HeatList.rest_lower (h : HeatList f X) (j : ℕ) (p : 0 < t) :
    X j ^ t ≤ rest X j t := by
  simpa only [zero_add,rest] using
    (h.rest_sum j p).le_tsum 0 (fun i _ => rpow_nonneg (h.1 (i+j)) _)

lemma HeatList.compare_rest (h : HeatList f X) (b : HeatList g Y)
    (e : ∀ m < j, X m = Y m) (p : 0 < t) (d : f t = g t) :
    rest X j t = rest Y j t := by
  have z : ∑ i ∈ range j, X i ^ t = ∑ i ∈ range j, Y i ^ t :=
    sum_congr rfl fun i w => by rw [e i (mem_range.mp w)]
  have w := h.sides j p
  rw [z,d,← b.sides j p] at w
  exact add_left_cancel w

end
end YMCS.Torus.ShortTrace
