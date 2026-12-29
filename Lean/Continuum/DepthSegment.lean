import DepthCharge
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

open Filter Topology

theorem Window.last_charge (u : Window s A ε K₀ L K C d h)
    (hr : ρ ≠ 0) (c : ∀ i < n+1, CloseMaps hs A ε (P i) (S i))
    (test : ∀ i, ∀ e : i ≤ n+1, n+1-i = h → Tested hs C d (pieceMap P i (n+1) e))
    (nd : 0 < D) (no : 0 ≤ η) (slack : exposure A h * η ≤ 1/8)
    (mn : m ≤ n)
    (base : ∀ i, m ≤ i → i ≤ n → RealStored hs ρ (allowance A h D (i-m)) (x i))
    (new : RealStored hs ρ E (x (n+1)))
    (res : ∀ i, m ≤ i → i < n+1 →
      fits hs (x (i+1) - (S i).run (x i)) (η*allowance A h D (i-m))) :
    RealStored hs ρ (allowance A h D (n+1-m)) (x (n+1)) := by
  refine ⟨⟨?_,new.1.2⟩,new.2⟩
  have a := u.propagation
  have p := u.size
  by_cases q : n+1-m < h
  · rw [show n+1-m = n-m+1 by omega,allowance_short (by omega)]
    exact u.short_charge (c n (Nat.lt_succ_self _)) no slack (allowance_pos a nd _ _).le
      (base n mn le_rfl).1.1 (res n mn (Nat.lt_succ_self _))
  have len : n+1-(n+1-h) = h := by omega
  let G := (7/8:ℝ)^((n+1-m-h)/h)*exposure A h*D
  have ep : 0 < exposure A h := zero_lt_one.trans_le (exposure_one a h)
  have gp : 0 ≤ G := by unfold G; positivity
  have back (i) (hi : n+1-h ≤ i) : allowance A h D (i-m) ≤ G :=
    allowance_back a nd.le (by omega)
  have r := u.depth_step (x := x) hr c (le_refl (n+1)) (Nat.sub_le (n+1) h) len
    (test _ _ len) gp (mul_nonneg no gp)
    (fun i hi it => ((base i (by omega) (by omega)).weaken (back i hi)).1)
    (trim_stored new.1)
    (fun i hi it => fits_weaken (res i (by omega) it) (mul_le_mul_of_nonneg_left (back i hi) no))
  rw [allowance_long p (le_of_not_gt q)]
  change fits hs _ (7/8 * G)
  exact fits_weaken r (by linarith only [mul_le_mul_of_nonneg_right slack gp])

theorem Segment.extend (prev : Segment hs ρ A D η h S m n x)
    (u : Window s A ε K₀ L K C d h)
    (hr : ρ ≠ 0) (c : ∀ i < n+1, CloseMaps hs A ε (P i) (S i))
    (test : ∀ i, ∀ e : i ≤ n+1, n+1-i = h → Tested hs C d (pieceMap P i (n+1) e))
    (nd : 0 < D) (no : 0 ≤ η) (slack : exposure A h * η ≤ 1/8)
    (mn : m ≤ n) {y : Family (M (n+1))} (new : RealStored hs ρ E y)
    (res : fits hs (y - (S n).run (x n)) (η*allowance A h D (n-m))) :
    ∃ z, Segment hs ρ A D η h S m (n+1) z ∧ z (n+1) = y := by
  let z := Function.update x (n+1) y
  have eq : z (n+1) = y := Function.update_self _ _ _
  have fix (i) (hi : i ≤ n) : z i = x i := Function.update_of_ne (by omega) _ _
  have b (i) (mi : m ≤ i) (hi : i ≤ n) :
      RealStored hs ρ (allowance A h D (i-m)) (z i) := fix i hi ▸ prev.live i mi hi
  have g (i) (mi : m ≤ i) (hi : i < n+1) :
      fits hs (z (i+1) - (S i).run (z i)) (η*allowance A h D (i-m)) := by
    rw [fix i (by omega)]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · rw [eq]; exact res
    rw [fix (i+1) lt]
    exact prev.cost i mi lt
  refine ⟨z,⟨?_,g⟩,eq⟩
  intro i mi hi
  rcases hi.eq_or_lt with rfl|lt
  · exact u.last_charge hr c test nd no slack mn b (eq ▸ new) g
  exact b i mi (by omega)

end
end YMCS.AnalyticHistory
