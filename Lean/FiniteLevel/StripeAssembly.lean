import MeshDeficit
/-!
# Every adjacent slice inherits its curvature budget from the five boxes
Both long strips use the same Jensen sum and the same finite lattice.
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
namespace Schedule
variable (B : Schedule) (l j : ℕ) {x y : ℕ}

lemma bend_le (a : 1 ≤ x) (b : x ≤ 3) (c : 1 ≤ y) (d : y ≤ 3) :
    lineBend (B.logs l j) x y ≤ deficit (B.logs l j) := by
  rw [deficit_split (B.rotation l j)]
  have u := B.v_reverse l j (a:=2) (b:=1) (by decide) (by decide)
  have v := B.v_reverse l j (a:=2) (b:=3) (by decide) (by decide)
  have l11 := (B.positive_line l j 1 1).2
  have l13 := (B.positive_line l j 1 3).2
  have l31 := (B.positive_line l j 3 1).2
  have l33 := (B.positive_line l j 3 3).2
  have l12 := (B.positive_line l j 1 2).2
  have l32 := (B.positive_line l j 3 2).2
  have l22 := (B.positive_line l j 2 2).2
  interval_cases x <;> interval_cases y <;> linarith only [l11,l13,l31,l33,l12,l32,l22,u,v]

lemma path_first (x : ℕ) :
    bend (B.pathLog l j x 0) = lineBend (B.logs l j) x 1 ∧
    headLog (B.pathLog l j x 0) = logCount (B.logs l j) x 1 := by
  simp only [bend,headLog,lineBend,logCount,B.path_left l j x (t:=1) (by decide),
    B.path_left l j x (t:=2) (by decide),B.path_left l j x (t:=3) (by decide),and_self]

lemma path_last (x : ℕ) :
    bend (B.pathLog l j x (B.count j)) = lineBend (B.logs l j) x 2 ∧
    headLog (B.pathLog l j x (B.count j)) = logCount (B.logs l j) x 2 := by
  simp only [bend,headLog,lineBend,logCount,B.path_right l j x (t:=1) (by decide),
    B.path_right l j x (t:=2) (by decide),B.path_right l j x (t:=3) (by decide),and_self]

theorem stripe (a : 1 ≤ x) (b : x ≤ 3) :
    Stripe (B.pathLog l j x) (B.count j) (deficit (B.logs l j)) := by
  refine ⟨B.count_pos j,B.path_samples l j x,fun t _ _ => B.path_mid l j x t,?_,?_,?_⟩
  · intro t c d
    rw [B.path_left l j x c,B.path_far l j x c,B.path_right l j x c,
      B.rotation l j t x 1 c a (by decide),B.rotation l j t x 3 c a (by decide),
      B.rotation l j t x 2 c a (by decide)]
    exact B.bend_le l j c d a b
  · rw [(B.path_first l j x).1]
    exact B.bend_le l j a b (by decide) (by decide)
  rw [(B.path_last l j x).1]
  exact B.bend_le l j a b (by decide) (by decide)

theorem rounded_between (a : 1 ≤ x) (b : x ≤ 3)
    (w : deficit (B.logs l j) ≤ 1/128) :
    Rounds (logCount (B.logs l j) x 1) (logCount (B.logs l j) x 2)
      (B.count j) (deficit (B.logs l j)) := by
  rw [← (B.path_first l j x).2,← (B.path_last l j x).2]
  exact (B.stripe l j a b).rounds w

end Schedule

#print axioms Schedule.bend_le
#print axioms Schedule.path_first
#print axioms Schedule.path_last
#print axioms Schedule.stripe
#print axioms Schedule.rounded_between

end FiveBox
end YMCS.Marked.FiniteLevel
