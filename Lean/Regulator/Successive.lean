import ScalarStep

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Occurrence CountableRows Vertices MeasureTheory Evaluation
noncomputable section
open Ward Ward.Path Ward.Link Torus OutputRow

variable {M : ℕ → Shape} (S : ∀ i, Map (M i) (M (i+1)))
    {s q C ρ : ℝ} (hs : 0 < s) (hc : 0 ≤ C) (hρ : ρ ≠ 0) {N : ℕ}
    (tested : ∀ n ≤ N, ∀ m, ∀ h : m < n, Tested hs C (q^(n-m)) (interval
      (I := fun i => Site (M i)) (X := fun i => Letter (M i)) S m n h.le))


include hc hρ tested

variable (x : ∀ i, Family (M i)) (f : ∀ i, Family (M (i+1))) (z : ℕ → ℂ)
    (Z : ∀ i, InputValue (M (i+1)) → ℂ) {K₀ K L : ℝ}

/-- One common radius and spatial rate at every depth. The inputs on
the fluctuation side are one integration at a time, for histories with
an admissible entering norm. The classical tests concern full intervals.
The removed scalar is included in the exact identity at each step. -/
theorem successive (hq : 0 ≤ q) (lt : q < 1) (h0 : 0 ≤ K₀) (hL : 0 ≤ L) (start : K₀ ≤ K)
    (budget : charge s C*(K₀ + (L+1)*(1-q)⁻¹) ≤ K)
    (initial : Stored hs ρ K₀ (x 0))
    (add : ∀ i < N, fits hs (x i) K →
      x (i+1) = (S i).run (x i) + f i ∧ IntegralRow hs ρ L (f i) (z i) (Z i)) :
    (∀ n ≤ N, fits hs (x n) K) ∧
    ∀ i < N, ∀ u, Complex.exp ((dropped (S i) (x i) + z i) + total (x (i+1)) u) =
      Complex.exp (oldAt (S i) (x i) u) * Z i u := by
  have uniform := bounded S hs hc hρ tested x f hq lt h0 hL start budget initial
    (fun i hi g => ⟨(add i hi g).1,(add i hi g).2.proof.1⟩)
  refine ⟨uniform,?_⟩
  intro i hi u
  obtain ⟨e,a⟩ := add i hi (uniform i hi.le)
  rw [e]
  exact step_identity (S i) (x i) (f i) a u

end
end YMCS.AnalyticHistory
