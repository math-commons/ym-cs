import Intervals
import History

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section
variable {I X : ℕ → Type*} [∀ n, Fintype (I n)] (S : Steps I X)
    (x : ∀ i, I i → Series (X i)) (f : ∀ i, I (i+1) → Series (X (i+1))) {N : ℕ}
    (center : ∀ i ≤ N, ∀ j, trim (x i j) = x i j)
    (step : ∀ i < N, x (i+1) = (S i).run (x i) + f i)

def advance (m n : ℕ) : (I m → Series (X m)) →+ (I n → Series (X n)) :=
  if h : m ≤ n then (interval S m n h).run else 0

theorem valid {m n : ℕ} (h : m ≤ n) : advance S m n = (interval S m n h).run := by
  rw [advance,dif_pos h]

include center step

/-- Expand the actual centered update. Fresh rows may depend on the
old interaction. There is no independent bound on a repeated product
of norms in this identity. -/
theorem expand {n : ℕ} (hn : n ≤ N) :
    x n = advance S 0 n (x 0) + ∑ i ∈ range n, advance S (i+1) n (f i) := by
  let y := fun i => advance S i n (x i)
  have link (i : ℕ) (hi : i ∈ range n) : advance S (i+1) n (f i) = y (i+1) - y i := by
    have h := mem_range.mp hi
    dsimp only [y]
    rw [step i (h.trans_le hn),map_add,valid _ h,valid _ h.le,longer S h,
      Arrow.sequential,add_sub_cancel_left]
  rw [sum_congr rfl link,sum_range_sub]
  dsimp only [y]
  rw [valid _ (le_refl n),trivial_interval,Arrow.once _ (center n hn)]
  abel

variable (W : ∀ i, I i → Weight (X i →₀ ℕ))

theorem estimate {n : ℕ} (hn : n ≤ N) (y : I n) :
    cost (W n y) (x n y) ≤ cost (W n y) (advance S 0 n (x 0) y) +
      ∑ i ∈ range n, cost (W n y) (advance S (i+1) n (f i) y) := by
  conv_lhs => rw [expand S x f center step hn,Pi.add_apply,Finset.sum_apply]
  exact (addCost _ _ _).trans (add_le_add le_rfl (sumCost _ _ _))

end
end YMCS.AnalyticHistory
