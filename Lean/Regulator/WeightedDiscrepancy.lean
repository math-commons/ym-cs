import WeightedWindow

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {M : ℕ → Shape} (P S : ∀ i, Map (M i) (M (i+1)))
    {s ε A ρ : ℝ} {hs : 0 < s} {N n m : ℕ}
    (x : ∀ i, Family (M i))
    {L K C d : ℝ} {h : ℕ}


variable (D : ∀ i, Domain (M i)) (scale : ℕ → ℝ)
    (f : ∀ i, Family (M (i+1)))

/-- The intended scale is the reciprocal inverse coupling. This controls
a centered discrepancy from small *new* additions, even if the individual
logarithms have only a fixed bound. The maps need only pass the original
interval tests at one length and on the original analytic disk. -/
theorem weighted_discrepancy
    (pos : ∀ i ≤ N, 0 ≤ scale i)
    (mono : ∀ i j, i ≤ j → j ≤ N → scale i ≤ scale j)
    (hr : ρ ≠ 0)
    (close : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (budget : Window s A ε 0 L K C d h)
    (tests : ∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = h → Tested hs C d (pieceMap P j r h'))
    (initial : fits hs (x 0) 0)
    (z0 : ∀ y, Scalar.value (x 0 y) 0 = 0)
    (inv : Invariant (D 0) ρ (x 0))
    (step : ∀ i < N, x (i+1) = (S i).run (x i) + f i ∧
      Tracks (D i) (D (i+1)) ρ (S i) ∧
      Stored hs ρ ((L+1)*scale (i+1)) (f i) ∧ Invariant (D (i+1)) ρ (f i)) :
    ∀ n ≤ N, Stored hs ρ (K*scale n) (x n) ∧ Invariant (D n) ρ (x n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have old (i) (hi : i < n) := ih i hi (hi.le.trans hn)
    have full (i) (hi : i < n) : Stored hs ρ (K*scale n) (x i) :=
      ⟨fits_weaken (hs := hs) (old i hi).1.1 (mul_le_mul_of_nonneg_left
        (mono _ _ hi.le hn) budget.start),(old i hi).1.2⟩
    have cent (j) : trim (x n j) = x n j := by
      cases n with
      | zero => exact trim_stored (show Stored hs ρ 0 (x 0) from ⟨initial,z0,inv.germ⟩) j
      | succ n =>
        obtain ⟨e,_,b,_⟩ := step n hn
        rw [e,Pi.add_apply,map_add,trim_stored b,fromRow,again]
    have paid : fits hs (x n) (K*scale n) := by
      refine weighted_window P S x (scale n) (pos _ hn) hr cent initial ?_ full close budget tests hn
      intro i hi
      obtain ⟨e,_,b,_⟩ := step i (hi.trans_le hn)
      have w := (close i (hi.trans_le hn)).diff (x i) _
        (mul_nonneg budget.start (pos _ hn)) (full i hi).1
      rw [e,add_sub_right_comm]
      exact fits_plus (hs := hs) w (fits_weaken (hs := hs) b.1 (mul_le_mul_of_nonneg_left (mono _ _ hi hn)
        (add_nonneg budget.fresh zero_le_one)))
    have b : Invariant (D n) ρ (x n) := by
      cases n with
      | zero => exact inv
      | succ i =>
        obtain ⟨eq,t,_,a⟩ := step i hn
        rw [eq]
        exact (t.transport (old i (Nat.lt_succ_self _)).2).more a
    exact ⟨⟨paid,fun j => (congrArg (fun r => Scalar.value r 0) (cent j)).symm.trans
      (Scalar.centered_trim _),b.germ⟩,b⟩

end
end YMCS.AnalyticHistory
