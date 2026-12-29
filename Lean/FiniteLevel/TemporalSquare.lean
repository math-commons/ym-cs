import SixBases
/-!
# One fixed spatial square and successive time doublings
Only one type of cell, with two sites along time, is used.
The comparison is between t and 2t with a common normalization.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

def cellBudget (r : ℕ) := window r / (5*((r:ℝ)+1))
structure Dyadic (F : Logs) (r : ℕ) : Prop where
  cap : count F ≤ r+1/8
  drop : timeLoss F 4 4 ≤ cellBudget r

variable {r l j : ℕ} {B : Schedule}

lemma Dyadic.test (h : Dyadic (B.logs l j) r) : Test (B.logs l j) r := by
  let F := B.logs l j
  have a : 0 ≤ bend (readings F) := (B.positive_line l j 4 4).2
  have y : 2*bend (readings F) ≤ cellBudget r := (B.loss_lower l j 4 4).trans h.drop
  have m : 5*((r:ℝ)+1)*(2*bend (readings F)) ≤ window r :=
    (le_div_iff₀' (by positivity : 0 < 5*((r:ℝ)+1))).mp y
  have p : bend (readings F) ≤ 1/2 := by
    linarith only [m,window_small r,mul_nonneg (Nat.cast_nonneg r) a]
  have e : exp (bend (readings F)) - 1 ≤ 2*bend (readings F) := by
    linarith only [Five.exp_estimate a p]
  have u : count F ≤ (r:ℝ)+1 := h.cap.trans (by linarith)
  have k := mul_le_mul_of_nonneg_left e (exp_pos (headLog (readings F))).le
  have q := mul_le_mul_of_nonneg_right u (by linarith only [a] : 0 ≤ 2*bend (readings F))
  refine ⟨h.cap,?_⟩
  change 5*(count F * (exp (bend (readings F))-1)) ≤ window r
  unfold count at q ⊢
  linarith only [k,q,m]

theorem dyadic_square (u : ∃ᶠ j in atTop, Dyadic (B.logs l j) r) : B.SquareTest l r :=
  u.mono fun _ v => v.test

theorem one_axis {F : Logs} (v : count F ≤ r+1/8)
    (q : ℝ)
    (a : q - cellBudget r / 3 ≤ F (2,4,4)-F (1,4,4))
    (b : F (4,4,4)-F (2,4,4) ≤ 2*q + cellBudget r / 3) :
    Dyadic F r := by
  refine ⟨v,?_⟩
  unfold timeLoss
  linarith only [a,b]

end SingleCut

#print axioms SingleCut.Dyadic.test
#print axioms SingleCut.dyadic_square
#print axioms SingleCut.one_axis

end FiveBox
end YMCS.Marked.FiniteLevel
