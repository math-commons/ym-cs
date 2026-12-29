import SweepChain
/-!
# Joint continuity of block averages and costs in the external field coordinates
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

namespace Sweep
open Jump Jump.Exchange Variance
variable (B C : Blocks Unit X)
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
  {w : X → ℝ} {f g : X → ℂ}
variable {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    [SecondCountableTopology D] {F : D → X → ℂ}
variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
include cw p z

lemma avg_cont (c : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (fun v => avg B ν w (F v))) := by
  have d : Continuous (Function.uncurry (fun v =>
      (B.bath cw p z).image (ν.prod Measure.count) w (F v))) :=
    (B.bath cw p z).joint_image cw p c
  have e (v : D) : (B.bath cw p z).image (ν.prod Measure.count) w (F v) =
      fun x => F v x - avg B ν w (F v) x :=
    generator B cw p z (c.comp (continuous_const.prodMk continuous_id))
  convert c.sub d using 1
  funext t
  simp only [Function.uncurry,Pi.sub_apply,e,sub_sub_cancel]

lemma loss_cont (c : Continuous (Function.uncurry F)) :
    Continuous (fun v => loss B ν w (F v)) := by
  unfold loss
  apply Continuous.mul continuous_const
  apply integrate_cont
  exact (cw.comp continuous_snd).mul ((c.sub (avg_cont B cw p z c)).norm.pow 2)

lemma remainder_cont (c : Continuous (Function.uncurry F)) (r : ℝ) :
    Continuous (fun v => remainder B ν w (F v) r) := by
  unfold remainder
  apply integrate_cont
  have q : Continuous (fun t : D × X × X => (t.1,t.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  exact ((excess_cont B cw r).comp continuous_snd).mul
    (((c.sub (avg_cont B cw p z c)).comp q).norm.pow 2)

theorem bill_cont (c : Continuous (Function.uncurry F)) (r : ℝ) (n : ℕ) :
    Continuous (fun v => bill B C ν w r n (F v)) := by
  induction n generalizing F B C with
  | zero =>
    simp only [bill,finalCost]
    have d := avg_cont B cw p z c
    exact (loss_cont B cw p z c).add
      (((continuous_const.mul (loss_cont C cw p z d)).add (remainder_cont C cw p z d r)).div_const _)
  | succ n ih =>
    simp only [bill]
    exact (loss_cont B cw p z c).add (ih C B (avg_cont B cw p z c))

end Sweep

#print axioms Sweep.avg_cont
#print axioms Sweep.loss_cont
#print axioms Sweep.remainder_cont
#print axioms Sweep.bill_cont

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
