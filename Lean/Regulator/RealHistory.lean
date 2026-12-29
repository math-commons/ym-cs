import RealContributions
import RealSubstitution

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


variable (D : ∀ n, Domain (M n))

/-- Real equalities on the entire comparison domain are available to
the next integration together with the original analytic norm. The
assumptions on one step need only be checked for such inputs. -/
theorem simultaneous (hq : 0 ≤ q) (lt : q < 1)
    (h0 : 0 ≤ K₀) (hL : 0 ≤ L) (start : K₀ ≤ K)
    (budget : charge s C*(K₀ + (L+1)*(1-q)⁻¹) ≤ K)
    (initial : fits hs (x 0) K₀) (z0 : ∀ y, Scalar.value (x 0 y) 0 = 0)
    (inv : Invariant (D 0) ρ (x 0))
    (add : ∀ i < N, fits hs (x i) K → Invariant (D i) ρ (x i) →
      x (i+1) = (S i).run (x i) + f i ∧ Tracks (D i) (D (i+1)) ρ (S i) ∧
      IntegralRow hs ρ L (f i) (z i) (Z i) ∧ Invariant (D (i+1)) ρ (f i)) :
    (∀ n ≤ N, fits hs (x n) K ∧ Invariant (D n) ρ (x n)) ∧
    ∀ i < N, ∀ u, Complex.exp ((dropped (S i) (x i) + z i) + total (x (i+1)) u) =
      Complex.exp (oldAt (S i) (x i) u) * Z i u := by
  have base : Stored hs ρ K₀ (x 0) := ⟨initial,z0,inv.germ⟩
  have a : ∀ n ≤ N, fits hs (x n) K ∧ Invariant (D n) ρ (x n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have t : ∀ l ≤ n, ∀ m, ∀ h : m < l, Tested hs C (q^(l-m))
          (interval (I := fun i => Site (M i)) (X := fun i => Letter (M i)) S m l h.le) :=
        fun l hl => tested l (hl.trans hn)
      have one (i) (hi : i < n) :=
        add i (hi.trans_le hn) (ih i hi (hi.le.trans hn)).1 (ih i hi (hi.le.trans hn)).2
      have bound := successive S hs hc hρ t x f z Z hq lt h0 hL start budget base
        (fun i hi _ => ⟨(one i hi).1,(one i hi).2.2.1⟩)
      refine ⟨bound.1 _ le_rfl,?_⟩
      cases n with
      | zero => exact inv
      | succ i =>
        obtain ⟨e,q,_,h⟩ := one i (Nat.lt_succ_self _)
        rw [e]
        exact (q.transport (ih _ (Nat.lt_succ_self _) (Nat.le_of_succ_le hn)).2).more h
  refine ⟨a,?_⟩
  intro i hi u
  obtain ⟨e,_,p,_⟩ := add i hi (a i hi.le).1 (a i hi.le).2
  rw [e]
  exact step_identity (S i) (x i) (f i) p u

end
end YMCS.AnalyticHistory
