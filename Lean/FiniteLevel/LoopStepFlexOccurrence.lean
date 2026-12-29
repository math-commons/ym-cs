import LoopStepFlexAtom
/-!
# Ordinary and marked occurrences with clipped radius and stripped high degree
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Flex

variable {η t δ M ε X : ℝ} {j p : ℕ}

structure Occ (t η δ ε : ℝ) where
  M : ℝ
  cap : Cap t η δ ε M
  p : ℕ
  j : ℕ
  r : ℕ
  mark : Bool
  pos : 0 < p
  strip : j ≤ p
  extra : r ≤ 2
  gain : mark → r = 0

namespace Occ

variable (a : Occ t η δ ε)

def left := (η/t)^a.j * (t*a.M)^a.p * a.M^a.r

def cost := δ^a.p * a.M^2 * if a.mark then ε else 1

def rem := a.j-(if a.mark then 1 else 0)

lemma left_nn : 0 ≤ a.left := by
  have ht := a.cap.pos
  have he := ht.trans_le a.cap.top
  have hm := a.cap.nn
  unfold left
  positivity

lemma cost_nn : 0 ≤ a.cost := by
  have hd := a.cap.delta
  have he := a.cap.eps
  unfold cost
  split <;> positivity

lemma bound (h : a.M ≤ X) :
    a.left ≤ a.cost * (η/δ*X)^a.rem := by
  have d : 0 ≤ η/δ := div_nonneg (a.cap.pos.le.trans a.cap.top) a.cap.delta.le
  refine le_trans (b := a.cost * (η/δ*a.M)^a.rem) ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
     (mul_nonneg d a.cap.nn) (mul_le_mul_of_nonneg_left h d) _) a.cost_nn)
  by_cases g : a.mark = true
  · simpa [left,cost,rem,g,a.gain g] using a.cap.mark a.pos a.strip
  · simpa [left,cost,rem,g] using a.cap.ordinary a.extra a.strip

end Occ
end Flex
end Step

#print axioms Step.Flex.Occ.left_nn
#print axioms Step.Flex.Occ.cost_nn
#print axioms Step.Flex.Occ.bound

end YMCS.Torus.WilsonLoop.Time
