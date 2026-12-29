import OneWindow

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
    (f : ∀ i, Family (M (i+1))) (z : ℕ → ℂ)
    (Z : ∀ i, InputValue (M (i+1)) → ℂ) (D : ∀ n, Domain (M n))

include c linear u in
/-- Only the reference intervals of exactly h steps are tested. Gauge
pairs and the restored scalar always follow the actual steps S. -/
theorem windows (hr : ρ ≠ 0)
    (initial : fits hs (x 0) K₀) (z0 : ∀ y, Scalar.value (x 0 y) 0 = 0)
    (inv : Invariant (D 0) ρ (x 0))
    (add : ∀ i < N, fits hs (x i) K → Invariant (D i) ρ (x i) →
      x (i+1) = (S i).run (x i) + f i ∧ Tracks (D i) (D (i+1)) ρ (S i) ∧
      IntegralRow hs ρ L (f i) (z i) (Z i) ∧ Invariant (D (i+1)) ρ (f i)) :
    (∀ n ≤ N, Stored hs ρ K (x n) ∧ Invariant (D n) ρ (x n)) ∧
    ∀ i < N, ∀ u, Complex.exp ((dropped (S i) (x i) + z i) + total (x (i+1)) u) =
      Complex.exp (oldAt (S i) (x i) u) * Z i u := by
  have bound : ∀ n ≤ N, Stored hs ρ K (x n) ∧ Invariant (D n) ρ (x n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have old (i) (hi : i < n) := ih i hi (hi.le.trans hn)
      have step (i) (hi : i < n) := add i (hi.trans_le hn) (old i hi).1.1 (old i hi).2
      have cent (j) : trim (x n j) = x n j := by
        cases n with
        | zero => exact trim_stored (show Stored hs ρ K₀ (x 0) from ⟨initial,z0,inv.germ⟩) j
        | succ n =>
          obtain ⟨e,_,b,_⟩ := step n (Nat.lt_succ_self _)
          rw [e,Pi.add_apply,map_add,trim_stored b.proof.1,fromRow,again]
      have paid : fits hs (x n) K := by
        refine one_window P S c x u linear hr cent initial ?_ (fun i hi => (old i hi).1) hn
        intro i hi
        obtain ⟨e,_,b,_⟩ := step i hi
        have w := (c i (hi.trans_le hn)).diff (x i) K (u.initial.trans u.start) (old i hi).1.1
        rw [e,add_sub_right_comm]
        exact fits_plus w b.proof.1.1
      have b : Invariant (D n) ρ (x n) := by
        cases n with
        | zero => exact inv
        | succ i =>
          obtain ⟨eq,t,_,a⟩ := step i (Nat.lt_succ_self _)
          rw [eq]
          exact (t.transport (old i (Nat.lt_succ_self _)).2).more a
      exact ⟨⟨paid,fun j => (congrArg (fun r => Scalar.value r 0) (cent j)).symm.trans
        (Scalar.centered_trim _),b.germ⟩,b⟩
  refine ⟨bound,?_⟩
  intro i hi v
  obtain ⟨eq,_,a,_⟩ := add i hi (bound i hi.le).1.1 (bound i hi.le).2
  rw [eq]
  exact step_identity (S i) (x i) (f i) a v

end
end YMCS.AnalyticHistory
