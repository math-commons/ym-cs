import WindowBudget

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {M : ℕ → Shape} (P S : ∀ i, Map (M i) (M (i+1)))
    {s ε A ρ : ℝ} {hs : 0 < s} {N n m : ℕ}
    (c : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (x : ∀ i, Family (M i))
    {K₀ L K C d : ℝ} {h : ℕ} (u : Window s A ε K₀ L K C d h)
    (linear : ∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = h → Tested hs C d (pieceMap P j r h'))

    (hr : ρ ≠ 0) (center : ∀ y, trim (x n y) = x n y)
    (initial : fits hs (x 0) K₀)
    (charged : ∀ i < n, fits hs (x (i+1) - (P i).run (x i)) (A*ε*K + (L+1)))
    (old : ∀ i < n, Stored hs ρ K (x i))

include hr center linear u c initial charged old in
theorem one_window (hn : n ≤ N) : fits hs (x n) K := by
  have a := u.propagation
  have ne := u.drift
  have hl := u.fresh
  have nk := u.initial.trans u.start
  have ok : 0 ≤ A*ε*K+(L+1) := by positivity
  by_cases short : n ≤ h
  · have t := error_window P S a c x ok charged center hn (Nat.zero_le n)
      0 u.initial (by rw [sub_zero]; exact initial)
    rw [map_zero,sub_zero] at t
    exact fits_weaken t ((u.slack (by omega)).trans (half_le_self nk))
  let i := n-h
  have size := u.size
  have it : i < n := by unfold i; omega
  have eq : n-i = h := by unfold i; omega
  have t := error_window P S a c x ok charged center hn it.le (x i)
    u.initial (by rw [sub_self]; intro j; simp [zeroCost,u.initial])
  obtain ⟨e,r,m⟩ := (linear n hn i it.le eq).move u.cost hr (old i it)
  have l : fits hs ((pieceMap P i n it.le).run (x i)) (e*K) :=
    m K nk (old i it).1
  have z := fits_plus t l
  rw [sub_add_cancel] at z
  refine fits_weaken z ?_
  linarith only [u.slack eq.le,mul_le_mul_of_nonneg_right (r.trans u.shrink) nk]


end
end YMCS.AnalyticHistory
