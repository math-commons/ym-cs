import TimeCell
/-!
# One time blocking factor on six unordered spatial bases
The leading count uses just the two cubes. The required precision of
the six differences has the same rank exponent as the five-box test.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open ConvexMesh

def OrderedBase (x y : ℕ) := 1 ≤ x ∧ x ≤ y ∧ y ≤ 3

structure Six (F : Logs) (r : ℕ) : Prop where
  count : exp (offset F) ≤ r+1/8
  loss : ∀ x y, OrderedBase x y → 6144*timeLoss F x y ≤ tolerance r

namespace Schedule
variable {B : Schedule} {l j r : ℕ}

theorem loss_reverse (B : Schedule) (l j : ℕ) {x y : ℕ} (a : 0 < x) (b : 0 < y) :
    timeLoss (B.logs l j) x y = timeLoss (B.logs l j) y x := by
  unfold timeLoss
  rw [B.exchange_logs l j (by decide) a b,B.exchange_logs l j (by decide) a b,
    B.exchange_logs l j (by decide) a b]

theorem six_jensen (h : Six (B.logs l j) r) : Jensen (B.logs l j) r := by
  refine ⟨h.count,?_⟩
  have g (x y : ℕ) (p : 1 ≤ x) (q : x ≤ 3) (a : 1 ≤ y) (b : y ≤ 3) :
      12288*lineBend (B.logs l j) x y ≤ tolerance r := by
    have e : 6144*timeLoss (B.logs l j) x y ≤ tolerance r := by
      rcases le_total x y with k|k
      · exact h.loss x y ⟨p,k,b⟩
      rw [B.loss_reverse l j p a]
      exact h.loss y x ⟨a,k,q⟩
    linarith only [e,B.loss_lower l j x y]
  rw [deficit_split (B.rotation l j)]
  linarith only [g 1 1 (by decide) (by decide) (by decide) (by decide),
    g 1 3 (by decide) (by decide) (by decide) (by decide),
    g 3 1 (by decide) (by decide) (by decide) (by decide),
    g 3 3 (by decide) (by decide) (by decide) (by decide),
    g 1 2 (by decide) (by decide) (by decide) (by decide),
    g 3 2 (by decide) (by decide) (by decide) (by decide),
    g 2 2 (by decide) (by decide) (by decide) (by decide)]

theorem six_test (h : ∃ᶠ j in atTop, Six (B.logs l j) r) :
    B.JensenTest l r := h.mono fun _ a => six_jensen a

end Schedule

theorem six_cells {F : Logs} {r : ℕ}
    (v : exp (offset F) ≤ r+1/8)
    (g : ∀ x y, OrderedBase x y → 18432*cellDiff F (2,1,1) (2,x,y) ≤ tolerance r ∧
      -tolerance r ≤ 18432*cellDiff F (2,1,1) (1,x,y)) :
    Six F r := by
  refine ⟨v,fun x y p => ?_⟩
  rw [doubled_cell]
  linarith only [g x y p]

#print axioms Schedule.loss_reverse
#print axioms Schedule.six_jensen
#print axioms Schedule.six_test
#print axioms six_cells

end FiveBox
end YMCS.Marked.FiniteLevel
