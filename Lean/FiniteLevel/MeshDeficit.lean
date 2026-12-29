import WilsonStripe
/-!
# The Jensen deficit as a sum of seven nonnegative line defects
The log count is a weighted average of three nonnegative log multiplicities.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

def deficit (F : Logs) := F little + 3*F triple + 3*F sheet + F cube - 8*F big

namespace ConvexMesh
def logCount (F : Logs) (x y : ℕ) := 2*F (1,x,y)-F (2,x,y)
def lineBend (F : Logs) (x y : ℕ) := F (1,x,y)+F (3,x,y)-2*F (2,x,y)

variable {F : Logs}

theorem offset_split (c : CyclicLogs F) :
    7 * offset F = 4*logCount F 1 1 + 2*logCount F 1 2 + logCount F 2 2 := by
  unfold offset bulk little big logCount
  simp only [c 2 1 1 (by decide) (by decide) (by decide),
    c 1 2 1 (by decide) (by decide) (by decide),
    c 2 1 2 (by decide) (by decide) (by decide),
    c 2 2 1 (by decide) (by decide) (by decide)]
  ring

theorem deficit_split (c : CyclicLogs F) :
    deficit F = lineBend F 1 1 + lineBend F 1 3 + lineBend F 3 1 + lineBend F 3 3 +
      2*lineBend F 1 2 + 2*lineBend F 3 2 + 4*lineBend F 2 2 := by
  unfold deficit little triple sheet cube big lineBend
  simp only [c 2 1 1 (by decide) (by decide) (by decide),
    c 1 2 1 (by decide) (by decide) (by decide),
    c 3 1 1 (by decide) (by decide) (by decide),
    c 1 3 1 (by decide) (by decide) (by decide),
    c 2 1 3 (by decide) (by decide) (by decide),
    c 3 2 1 (by decide) (by decide) (by decide),
    c 3 1 3 (by decide) (by decide) (by decide),
    c 3 3 1 (by decide) (by decide) (by decide),
    c 2 3 1 (by decide) (by decide) (by decide),
    c 2 1 2 (by decide) (by decide) (by decide),
    c 2 2 1 (by decide) (by decide) (by decide),
    c 3 1 2 (by decide) (by decide) (by decide),
    c 2 3 2 (by decide) (by decide) (by decide),
    c 3 3 2 (by decide) (by decide) (by decide),
    c 3 2 2 (by decide) (by decide) (by decide)]
  ring

end ConvexMesh
open ConvexMesh
namespace Schedule

variable (B : Schedule) (l j x y : ℕ)

theorem samples : Samples (fun t => B.logs l j (t,x,y)) := by
  have a := (B.genuine l j x y).sampled (B.count_two j)
  refine ⟨_,a.1,a.2.1,?_⟩
  intro n h
  dsimp only
  rw [B.log_eq l j h,Nat.mul_comm n]
  exact a.2.2 _ h

lemma positive_line : 0 ≤ logCount (B.logs l j) x y ∧ 0 ≤ lineBend (B.logs l j) x y :=
  (B.samples l j x y).nonneg

theorem deficit_nonneg : 0 ≤ deficit (B.logs l j) := by
  rw [deficit_split (B.rotation l j)]
  linarith only [(B.positive_line l j 1 1).2,
    (B.positive_line l j 1 3).2,
    (B.positive_line l j 3 1).2,
    (B.positive_line l j 3 3).2,
    (B.positive_line l j 1 2).2,
    (B.positive_line l j 3 2).2,
    (B.positive_line l j 2 2).2]

lemma v_reverse {a b : ℕ} (p : 0 < a) (q : 0 < b) :
    lineBend (B.logs l j) a b = lineBend (B.logs l j) b a := by
  unfold lineBend
  rw [B.exchange_logs l j (t:=1) (by decide) p q,B.exchange_logs l j (t:=3) (by decide) p q,
    B.exchange_logs l j (t:=2) (by decide) p q]

lemma h_reverse {a b : ℕ} (p : 0 < a) (q : 0 < b) :
    logCount (B.logs l j) a b = logCount (B.logs l j) b a := by
  unfold logCount
  rw [B.exchange_logs l j (t:=1) (by decide) p q,B.exchange_logs l j (t:=2) (by decide) p q]

end Schedule

#print axioms ConvexMesh.offset_split
#print axioms ConvexMesh.deficit_split
#print axioms Schedule.samples
#print axioms Schedule.positive_line
#print axioms Schedule.deficit_nonneg
#print axioms Schedule.v_reverse
#print axioms Schedule.h_reverse

end FiveBox
end YMCS.Marked.FiniteLevel
