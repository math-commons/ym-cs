import DepthGeometric

/-! The stored interaction budget has a quarter to spare. This holds
also for the allowed nonzero initial family. -/
set_option autoImplicit false
namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {M : ℕ → Shape} {P S : ∀ i, Map (M i) (M (i+1))}
    {s ε A ρ : ℝ} {hs : 0 < s} {N n m : ℕ}
    {x : ∀ i, Family (M i)}
    {K₀ L K C d : ℝ} {h : ℕ} {D E η : ℝ}


lemma Window.positive (u : Window s A ε K₀ L K C d h) : 0 < K := by
  have a := zero_lt_one.trans_le (exposure_one u.propagation h)
  have b := u.initial
  have e := u.fresh
  exact lt_of_lt_of_le (by positivity) u.budget

theorem Window.reserve_at (u : Window s A ε K₀ L K C d h)
    (hr : ρ ≠ 0) (c : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (linear : ∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = h → Tested hs C d (pieceMap P j r h'))
    (initial : fits hs (x 0) K₀)
    (charged : ∀ i < n, fits hs (x (i+1) - (P i).run (x i)) (A*ε*K + (L+1)))
    (old : ∀ i ≤ n, Stored hs ρ K (x i)) (hn : n ≤ N) :
    Stored hs ρ (3*K/4) (x n) := by
  refine ⟨?_,(old n le_rfl).2⟩
  have a := u.propagation
  have ne := u.drift
  have f := u.fresh
  have k := u.positive
  have z : 0 ≤ A*ε*K + (L+1) := by positivity
  have e := trim_stored (old n le_rfl)
  by_cases q : n ≤ h
  · have t := error_window P S a c x z charged e hn (Nat.zero_le n)
      0 u.initial (by rw [sub_zero]; exact initial)
    rw [map_zero,sub_zero] at t
    exact fits_weaken t ((u.slack (by omega)).trans (by linarith))
  let i := n-h
  have it : i ≤ n := Nat.sub_le _ _
  have l : n-i = h := by unfold i; omega
  have t := exact_window (x := x) a c z i (fun j _ => charged j) e hn le_rfl it (x i)
    (show (0:ℝ) ≤ 0 from le_rfl) (by rw [sub_self]; intro j; simp [zeroCost])
  rw [mul_zero,zero_add] at t
  obtain ⟨r,b,v⟩ := (linear n hn i it l).move u.cost hr (old i it)
  have p : fits hs ((pieceMap P i n it).run (x i)) (r*K) :=
    v K k.le (old i it).1
  have g := fits_plus t p
  rw [sub_add_cancel] at g
  refine fits_weaken g ?_
  linarith only [u.residual l.le,mul_le_mul_of_nonneg_right (b.trans u.shrink) k.le]

variable (P S x) (f : ∀ i, Family (M (i+1))) (z : ℕ → ℂ)
    (Z : ∀ i, InputValue (M (i+1)) → ℂ) (dom : ∀ n, Domain (M n))

/-- Exactly the inputs to windows. No assumption of decay in the
number of working steps appears in the conclusion's proof. -/
theorem Window.reserve (u : Window s A ε K₀ L K C d h)
    (hr : ρ ≠ 0) (c : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (linear : ∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = h → Tested hs C d (pieceMap P j r h'))
    (initial : fits hs (x 0) K₀) (z0 : ∀ y, Scalar.value (x 0 y) 0 = 0)
    (inv : Invariant (dom 0) ρ (x 0))
    (add : ∀ i < N, fits hs (x i) K → Invariant (dom i) ρ (x i) →
      x (i+1) = (S i).run (x i) + f i ∧ Tracks (dom i) (dom (i+1)) ρ (S i) ∧
      IntegralRow hs ρ L (f i) (z i) (Z i) ∧ Invariant (dom (i+1)) ρ (f i)) :
    ∀ n ≤ N, Stored hs ρ (3*K/4) (x n) ∧ Invariant (dom n) ρ (x n) := by
  have r := (windows P S c x u linear f z Z dom hr initial z0 inv add).1
  intro n hn
  refine ⟨u.reserve_at hr c linear initial ?_ (fun i hi => (r i (hi.trans hn)).1) hn,
    (r n hn).2⟩
  intro i hi
  have h := hi.trans_le hn
  have b := r i h.le
  obtain ⟨e,_,p,_⟩ := add i h b.1.1 b.2
  have w := (c i h).diff (x i) K u.positive.le b.1.1
  rw [e,add_sub_right_comm]
  exact fits_plus w p.proof.1.1

end
end YMCS.AnalyticHistory
