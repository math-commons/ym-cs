import ActualInterval

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section
variable {I X : ℕ → Type*} [∀ n, Fintype (I n)] (S : Steps I X)
    (x : ∀ i, I i → Series (X i)) (f : ∀ i, I (i+1) → Series (X (i+1))) {N : ℕ}
    (center : ∀ i ≤ N, ∀ j, trim (x i j) = x i j)
    (step : ∀ i < N, x (i+1) = (S i).run (x i) + f i)

variable (W : ∀ i, I i → Weight (X i →₀ ℕ))

def Gain (W : ∀ i, I i → Weight (X i →₀ ℕ)) (N : ℕ) (q T : ℝ)
    {m : ℕ} (G : I m → Series (X m)) :=
  ∀ n ≤ N, ∀ h : m ≤ n, ∃ a, a ≤ T*q^(n-m) ∧
    Moves (interval S m n h) (W m) (W n) G a

theorem realized {T q a : ℝ} {m : ℕ} {G : I m → Series (X m)}
    (h : Gain S W N q T G) (ha : 0 ≤ a) (g : Good W G a) :
    Carries S W N q T G a := by
  intro n hn hmn y
  obtain ⟨d,hd,e⟩ := h n hn hmn
  rw [← mul_assoc]
  exact (e a ha g y).trans (mul_le_mul_of_nonneg_right hd ha)

include center step
/-- Full weighted coefficient induction. Only the histories admitted by
earlier bounds are tested, for both the local estimate and its transport. -/
theorem density {T q K₀ K C : ℝ} (hq : 0 ≤ q) (lt : q < 1)
    (hT : 0 ≤ T) (h0 : 0 ≤ K₀) (hC : 0 ≤ C) (start : K₀ ≤ K)
    (budget : T*(K₀ + (C+1)*(1-q)⁻¹) ≤ K)
    (initial : Good W (x 0) K₀) (first : Gain S W N q T (x 0))
    (fresh : ∀ i < N, Good W (x i) K → Good W (f i) (C+1) ∧ Gain S W N q T (f i)) :
    ∀ n ≤ N, Good W (x n) K := by
  refine uniform S x f center step W hq lt hT h0 hC start budget initial
    (realized S W first h0 initial) ?_
  intro i hi h
  obtain ⟨b,g⟩ := fresh i hi h
  exact realized S W g (by positivity) b

end
end YMCS.AnalyticHistory
