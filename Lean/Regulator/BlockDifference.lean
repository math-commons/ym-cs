import CellVariation

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {M : ℕ → Shape} (P S : ∀ i, Map (M i) (M (i+1)))
    {s ε A ρ : ℝ} {hs : 0 < s} {N n m : ℕ}
    (ha : 0 ≤ A) (he : 0 ≤ ε) (c : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (x : ∀ i, Family (M i))

abbrev pieceMap (i j : ℕ) (h : i ≤ j) : Map (M i) (M j) :=
  interval (I := fun i => Site (M i)) (X := fun i => Letter (M i)) P i j h

variable {D E : ℝ} (ne : 0 ≤ E)
    (e : ∀ i < n, fits hs (x (i+1) - (P i).run (x i)) E)
    (center : ∀ j, trim (x n j) = x n j)

lemma same_arrow {I X : Type*} [Fintype I] (F : I → Series X) (j : I) :
    (Arrow.same I X).run F j = trim (F j) := by
  change (∑ i ∈ univ.filter (fun i => i = j), pull variableRow oneRow (F i)) = trim (F j)
  rw [sum_eq_single_of_mem j (by simp)]
  · exact congrArg trim (AbsoluteComposition.identity _)
  · intro i hi hn
    exact (hn (mem_filter.mp hi).2).elim

include center c ha ne e in
theorem error_window (hn : n ≤ N) (h : m ≤ n) (y : Family (M m))
    (nd : 0 ≤ D) (old : fits hs (x m - y) D) :
    fits hs (x n - (pieceMap P m n h).run y) ((A+2)^(n-m)*(D+E)) := by
  induction h using Nat.decreasingInduction generalizing D with
  | self =>
    rw [pieceMap,trivial_interval,Nat.sub_self,pow_zero,one_mul]
    intro j
    rw [Pi.sub_apply,same_arrow,← center j,← map_sub]
    exact (no_loss _ _).trans ((old j).trans (le_add_of_nonneg_right ne))
  | of_succ m h ih =>
    have one := (c m (h.trans_le hn)).map (x m - y) D nd old
    rw [map_sub] at one
    have g := fits_plus (e m h) one
    rw [sub_add_sub_cancel] at g
    have k := ih ((P m).run y) (by positivity) g
    rw [pieceMap,longer _ h,← Arrow.sequential]
    refine fits_weaken k ?_
    rw [show n - m = n - (m+1) + 1 by omega,pow_succ,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith


end
end YMCS.AnalyticHistory
