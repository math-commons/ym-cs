import ProjectSeries
import KernelRows

/-!
# An image bound in the anchored norm after identifying all repeated slots
-/

namespace YMCS.ImageRows
open ProjectSeries SpatialCost AbsoluteSeries KernelRows Matrix Finset Real
noncomputable section
variable {I J H M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

theorem costNeg (w : Weight N) (x : A N) : cost w (-x) = cost w x := by
  simpa using scaleCost w x (-1)

theorem costDiff (w : Weight N) (x y : A N) : cost w (x-y) ≤ cost w x + cost w y := by
  rw [sub_eq_add_neg]
  exact (addCost w x (-y)).trans_eq (by rw [costNeg])

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H]

set_option maxHeartbeats 650000 in
theorem tail (τ : M →+ N) (w : Weight N) {U : Matrix I I (A M)}
    {K : Matrix J J (A N)} (proj : I → J) (s : I → A N) (x : I)
    (hx : s x = 1) (sign : ∀ y, s y = 1 ∨ s y = -1)
    (eq : U.map (fold τ) * SpinCover.lift proj s = SpinCover.lift proj s * K)
    (g : Geometry I M) {C d : ℝ} (nn : 0 ≤ d) (row : Rows g U C)
    (reduce : ∀ y, proj y = proj x → y ≠ x →
        cost w (fold τ (U x y)) ≤ d * cost (g.edge x y) (U x y)) :
    cost w (K (proj x) (proj x) - fold τ (U x x)) ≤ d*C := by
  let z := fun y => if proj y = proj x then fold τ (U x y) * s y else 0
  have start : K (proj x) (proj x) = ∑ y, z y := SpinCover.diagonal (A := U.map (fold τ)) (a := K) proj s x hx eq
  have main : z x = fold τ (U x x) := by simp [z,hx]
  have split := sum_erase_add univ z (mem_univ x)
  rw [main] at split
  rw [start,← split,add_sub_cancel_right]
  apply (sumCost w _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row x) nn)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset x univ)
    (fun _ _ _ => mul_nonneg nn (nonneg _ _)))
  apply sum_le_sum
  intro y hy
  unfold z
  split
  · rename_i he
    have h := reduce y he (mem_erase.mp hy).1
    rcases sign y with e|e <;> simp [e,costNeg] <;> exact h
  · rw [zeroCost]
    exact mul_nonneg nn (nonneg _ _)

variable {L P Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    [Finite Y] [Finite Z]

theorem compare (p : I → Y) (a : L → Y) (t : J → Z) (b : P → Z)
    (f : Y → Z) (proj : I → J) (proj' : I → H) (h : L → P)
    (base : ∀ i, t (proj i) = f (p i)) (slot : ∀ j, b (h j) = f (a j))
    (lip : LipschitzWith 1 f)
    (U : Matrix I I (A (L →₀ ℕ))) (K : Matrix J J (A (P →₀ ℕ)))
    (K' : Matrix H H (A (P →₀ ℕ)))
    (s s' : I → A (P →₀ ℕ)) (x : I)
    (hx : s x = 1) (hx' : s' x = 1)
    (sign : ∀ y, s y = 1 ∨ s y = -1) (sign' : ∀ y, s' y = 1 ∨ s' y = -1)
    (eq : U.map (fold (Finsupp.mapDomain.addMonoidHom h)) * SpinCover.lift proj s =
      SpinCover.lift proj s * K)
    (eq' : U.map (fold (Finsupp.mapDomain.addMonoidHom h)) * SpinCover.lift proj' s' =
      SpinCover.lift proj' s' * K')
    {C c r D : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (sep : ∀ y, proj y = proj x → y ≠ x → D ≤ dist (p x) (p y))
    (sub : ∀ y, proj' y = proj' x → proj y = proj x)
    (row : Rows (actual p a (add_nonneg hr hc)) U C) :
    cost ((actual t b hr).edge (proj x) (proj x)) (K' (proj' x) (proj' x) - K (proj x) (proj x)) ≤
    2*(exp (-c * D)*C) := by
  let τ : (L →₀ ℕ) →+ (P →₀ ℕ) := Finsupp.mapDomain.addMonoidHom h
  let w := (actual t b hr).edge (proj x) (proj x)
  have cut (y : I) (he : proj y = proj x) (ne : y ≠ x) :
      cost w (fold τ (U x y)) ≤ exp (-c * D) *
        cost ((actual p a (add_nonneg hr hc)).edge x y) (U x y) := by
    refine (spare p a t b f proj h base slot hr hc lip x y _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sep y he ne) (neg_nonpos.mpr hc))) (nonneg _ _)
  rw [← sub_sub_sub_cancel_right _ _ (fold τ (U x x)),two_mul]
  exact (costDiff w _ _).trans (add_le_add
    (tail τ w proj' s' x hx' sign' eq' _ (exp_pos _).le row fun y he => cut y (sub y he))
    (tail τ w proj s x hx sign eq _ (exp_pos _).le row cut))

end
end YMCS.ImageRows
