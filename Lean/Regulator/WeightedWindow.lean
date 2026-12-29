import OneWindow

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {M : ℕ → Shape} (P S : ∀ i, Map (M i) (M (i+1)))
    {s ε A ρ : ℝ} {hs : 0 < s} {N n m : ℕ}
    (x : ∀ i, Family (M i))
    {L K C d : ℝ} {h : ℕ}


/-- Freeze an arbitrary nonnegative scale at the last grid of the interval.
This version of the interval test has no additive error independent
of that scale. In particular it does not spend one unit per integration. -/
theorem weighted_window (scale : ℝ) (nn : 0 ≤ scale)
    (hr : ρ ≠ 0) (center : ∀ y, trim (x n y) = x n y)
    (initial : fits hs (x 0) 0)
    (charged : ∀ i < n,
      fits hs (x (i+1) - (P i).run (x i)) (A*ε*(K*scale) + (L+1)*scale))
    (old : ∀ i < n, Stored hs ρ (K*scale) (x i))
    (close : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (budget : Window s A ε 0 L K C d h)
    (tests : ∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = h → Tested hs C d (pieceMap P j r h'))
    (hn : n ≤ N) : fits hs (x n) (K*scale) := by
  have a := budget.propagation
  have ne := budget.drift
  have hl := budget.fresh
  have nk : 0 ≤ K := budget.start
  have sk := mul_nonneg nk nn
  have ok : 0 ≤ A*ε*(K*scale)+(L+1)*scale := by positivity
  have slack {j} (p : j ≤ h) :
      (A+2)^j * (0 + (A*ε*(K*scale)+(L+1)*scale)) ≤ K*scale/2 := by
    linarith only [mul_le_mul_of_nonneg_right (budget.slack p) nn]
  by_cases short : n ≤ h
  · have t := error_window P S a close x ok charged center hn (Nat.zero_le n)
      0 le_rfl (by rw [sub_zero]; exact initial)
    rw [map_zero,sub_zero] at t
    exact fits_weaken t ((slack (by omega)).trans (half_le_self sk))
  let i := n-h
  have size := budget.size
  have it : i < n := by unfold i; omega
  have eq : n-i = h := by unfold i; omega
  have t := error_window P S a close x ok charged center hn it.le (x i)
    (le_refl 0) (by rw [sub_self]; intro j; simp [zeroCost])
  obtain ⟨e,r,m⟩ := (tests n hn i it.le eq).move budget.cost hr (old i it)
  have l : fits hs ((pieceMap P i n it.le).run (x i)) (e*(K*scale)) :=
    m _ sk (old i it).1
  have z := fits_plus t l
  rw [sub_add_cancel] at z
  refine fits_weaken z ?_
  linarith only [slack eq.le,mul_le_mul_of_nonneg_right (r.trans budget.shrink) sk]

end
end YMCS.AnalyticHistory
