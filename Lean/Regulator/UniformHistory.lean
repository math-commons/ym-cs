import ExactHistory

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section
variable {I X : ℕ → Type*} [∀ n, Fintype (I n)] (S : Steps I X)
    (x : ∀ i, I i → Series (X i)) (f : ∀ i, I (i+1) → Series (X (i+1))) {N : ℕ}
    (center : ∀ i ≤ N, ∀ j, trim (x i j) = x i j)
    (step : ∀ i < N, x (i+1) = (S i).run (x i) + f i)

variable (W : ∀ i, I i → Weight (X i →₀ ℕ))

def Good (W : ∀ i, I i → Weight (X i →₀ ℕ)) {n : ℕ} (G : I n → Series (X n)) (a : ℝ) :=
  ∀ y, cost (W n y) (G y) ≤ a

/-- The assertion is per creation family. In particular T multiplies
each contribution once, including when its age is zero. -/
def Carries (W : ∀ i, I i → Weight (X i →₀ ℕ))
    (N : ℕ) (q T : ℝ) {m : ℕ} (G : I m → Series (X m)) (a : ℝ) :=
  ∀ n ≤ N, ∀ h : m ≤ n,
    Good W ((interval S m n h).run G) (T * (q^(n-m) * a))

include center step

theorem uniform {T q K₀ K C : ℝ} (hq : 0 ≤ q) (lt : q < 1)
    (hT : 0 ≤ T) (h0 : 0 ≤ K₀) (hC : 0 ≤ C) (start : K₀ ≤ K)
    (budget : T*(K₀ + (C+1)*(1-q)⁻¹) ≤ K)
    (initial : Good W (x 0) K₀) (first : Carries S W N q T (x 0) K₀)
    (fresh : ∀ i < N, Good W (x i) K → Carries S W N q T (f i) (C+1)) :
    ∀ n ≤ N, Good W (x n) K := by

  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn y
    by_cases z : n = 0
    · subst n
      exact (initial y).trans start
    refine (estimate S x f center step W hn y).trans ?_
    have one : cost (W n y) (advance S 0 n (x 0) y) ≤ T*(q^n*K₀) := by
      rw [valid _ (Nat.zero_le n)]
      exact first n hn (Nat.zero_le n) y
    have each (i) (hi : i ∈ range n) :
        cost (W n y) (advance S (i+1) n (f i) y) ≤ T*(q^(n-1-i)*(C+1)) := by
      have h := mem_range.mp hi
      rw [valid _ h,show n-1-i = n-(i+1) by omega]
      exact fresh i (h.trans_le hn) (ih i h (h.le.trans hn)) n hn h y
    refine (add_le_add one (sum_le_sum each)).trans ?_
    rw [← mul_sum,← mul_add,← sum_range_reflect (fun i => q^(n-1-i)*(C+1)) n]
    have e (i) (hi : i ∈ range n) : q^(n-1-(n-1-i))*(C+1) = q^i*(C+1) := by
      have := mem_range.mp hi
      rw [show n-1-(n-1-i) = i by omega]
    rw [sum_congr rfl e]
    exact (Anchored.all_ages hq lt (by positivity) hT h0 (u := fun _ => C+1)
      (fun _ _ => le_rfl)).trans budget

end
end YMCS.AnalyticHistory
