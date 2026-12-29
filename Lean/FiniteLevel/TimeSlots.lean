import TimeSites
/-!
# A normalized Haar product for even and odd link slots
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace Decimation
open MeasureTheory
variable {M : Shape}

abbrev Pair (M : Shape) := Torus.Field M × Torus.Field M

def join (p : Pair M) : Torus.Field (twice M) := fun e =>
  if odd e.1 then p.2 (parent e.1,e.2) else p.1 (parent e.1,e.2)

lemma even_slot (p : Pair M) (x : Site M) (i : Axis) :
    join p (lift x false,i) = p.1 (x,i) := by simp [join,odd_lift,parent_lift]

lemma odd_slot (p : Pair M) (x : Site M) (i : Axis) :
    join p (lift x true,i) = p.2 (x,i) := by simp [join,odd_lift,parent_lift]

lemma join_surj (M : Shape) : Function.Surjective (join (M:=M)) := by
  intro U
  refine ⟨(fun e => U (lift e.1 false,e.2),fun e => U (lift e.1 true,e.2)),?_⟩
  funext e
  rcases e with ⟨x,i⟩
  conv_lhs => rw [← lift_parent x]
  cases h : odd x
  · rw [even_slot]
    simp only [← h,lift_parent]
  rw [odd_slot]
  simp only [← h,lift_parent]

lemma join_cont (M : Shape) : Continuous (join (M:=M)) := by
  apply continuous_pi
  intro e
  unfold join
  split <;> fun_prop

lemma join_law (M : Shape) :
    MeasurePreserving join ((prior M).prod (prior M)) (prior (twice M)) := by
  letI : (prior M).IsHaarMeasure := Measure.pi.isHaarMeasure _
  letI : (prior (twice M)).IsHaarMeasure := Measure.pi.isHaarMeasure _
  letI : ((prior M).prod (prior M)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  apply Bridge.preserve (join_cont M)
  · funext e
    simp [join]
  · intro U V
    funext e
    simp only [join,Pi.mul_apply,Prod.fst_mul,Prod.snd_mul]
    split <;> rfl
  exact join_surj M

end Decimation

#print axioms Decimation.even_slot
#print axioms Decimation.odd_slot
#print axioms Decimation.join_surj
#print axioms Decimation.join_cont
#print axioms Decimation.join_law

end FiveBox
end YMCS.Marked.FiniteLevel
