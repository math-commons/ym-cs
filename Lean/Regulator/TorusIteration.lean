import TorusTransfer

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section

open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow

variable {M : ℕ → Shape} (S : ∀ i, Map (M i) (M (i+1)))
    {s q C ρ : ℝ} (hs : 0 < s) (hc : 0 ≤ C) (hρ : ρ ≠ 0) {N : ℕ}
    (tested : ∀ n ≤ N, ∀ m, ∀ h : m < n, Tested hs C (q^(n-m)) (interval
      (I := fun i => Site (M i)) (X := fun i => Letter (M i)) S m n h.le))

def norms {s : ℝ} (hs : 0 < s) (M : ℕ → Shape) := fun i => weights hs (M i)

include hc hρ tested

theorem admitted {a : ℝ} {m : ℕ} {F : Family (M m)} (h : Stored hs ρ a F) :
    Gain (I := fun i => Site (M i)) (X := fun i => Letter (M i))
      S (norms hs M) N q (charge s C) (m := m) F := by
  intro n hn hmn
  rcases hmn.eq_or_lt with rfl|g
  · refine ⟨1,by simpa using charge_ge hs C,?_⟩
    intro b _ prev y
    rw [trivial_interval,Arrow.once _ (trim_stored h),one_mul]
    exact prev y
  exact (tested n hn m g).move hc hρ h

variable (x : ∀ i, Family (M i)) (f : ∀ i, Family (M (i+1)))
    {K₀ K L : ℝ}

def fits {H : Shape} {s : ℝ} (hs : 0 < s) (F : Family H) (b : ℝ) :=
  ∀ y, cost (weights hs H y) (F y) ≤ b

/-- On a true sequence of tori the scalar interval estimate is a
conclusion, obtained from tests of the composed link and curl rows. -/
theorem bounded (hq : 0 ≤ q) (lt : q < 1) (h0 : 0 ≤ K₀) (hL : 0 ≤ L) (start : K₀ ≤ K)
    (budget : charge s C*(K₀ + (L+1)*(1-q)⁻¹) ≤ K)
    (initial : Stored hs ρ K₀ (x 0))
    (add : ∀ i < N, fits hs (x i) K →
      x (i+1) = (S i).run (x i) + f i ∧ Stored hs ρ (L+1) (f i)) :
    ∀ n ≤ N, fits hs (x n) K := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have a (i : ℕ) (hi : i < n) :=
      add i (hi.trans_le hn) (ih i hi (hi.le.trans hn))
    have cent (i : ℕ) (hi : i ≤ n) (j : Site (M i)) : trim (x i j) = x i j := by
      cases i with
      | zero => exact trim_stored initial j
      | succ i =>
        obtain ⟨h,hh⟩ := a i hi
        rw [h,Pi.add_apply,map_add,trim_stored hh,fromRow,again]
    have t : ∀ l ≤ n, ∀ m, ∀ h : m < l, Tested hs C (q^(l-m))
        (interval (I := fun i => Site (M i)) (X := fun i => Letter (M i)) S m l h.le) :=
      fun l hl => tested l (hl.trans hn)
    refine density (I := fun i => Site (M i)) (X := fun i => Letter (M i)) S x f cent
      (fun i hi => (a i hi).1) (norms hs M) hq lt charge_pos h0 hL start budget
      initial.1 (admitted S hs hc hρ t initial) ?_ n le_rfl
    intro i hi _
    exact ⟨(a i hi).2.1,admitted S hs hc hρ t (m := i+1) (a i hi).2⟩

end
end YMCS.AnalyticHistory
