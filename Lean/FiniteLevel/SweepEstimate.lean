import SweepChoice
/-!
# The projected variance bound integrated over all exterior labels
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

lemma adjusted_cont (c : Continuous (Function.uncurry F)) (r : ℝ) :
    Continuous (fun v => adjusted B ν w r (F v)) := by
  unfold adjusted
  apply integrate_cont
  exact ((error_cont B cw r).comp continuous_snd).mul
    ((c.sub (avg_cont B cw p z c)).norm.pow 2)

lemma last_cont (c : Continuous (Function.uncurry F)) (r : ℝ) :
    Continuous (fun v => last B ν w r (F v)) := by
  have d := loss_cont B cw p z c
  have h : Continuous (fun v =>
      ((1+r) * loss B ν w (F v) + adjusted B ν w r (F v)) / 2) :=
    ((continuous_const.mul d).add (adjusted_cont B cw p z c r)).div_const _
  by_cases e : chi B ν w < 1
  · simp only [last,if_pos e]
    exact h.min (d.div_const _)
  simp only [last,if_neg e]
  exact h

lemma charge_cont (c : Continuous (Function.uncurry F)) (r : ℝ) (n : ℕ) :
    Continuous (fun v => charge B C ν w r n (F v)) := by
  induction n generalizing F B C with
  | zero =>
    simp only [charge]
    exact (loss_cont B cw p z c).add (last_cont C cw p z (avg_cont B cw p z c) r)
  | succ n ih =>
    simp only [charge]
    exact (loss_cont B cw p z c).add (ih C B (avg_cont B cw p z c))

def estimate (K : Kernel X Unit) (ν : Measure X) (w : X → ℝ) (r : ℝ) (n : ℕ) :=
  ∫ t, charge B C ν w r n (K.direction w t) ∂ν.prod ν

theorem control (a : Valid B ν) (b : Valid C ν) (k : Covers B C) (l : Covers C B)
    (K : Kernel X Unit) (r : ℝ) (n : ℕ) :
    K.variation ν w ≤ estimate B C K ν w r n := by
  have c := K.direction_cont cw p
  apply integral_mono (continuous_int (Update.joint_spread cw c))
    (continuous_int (charge_cont B C cw p z c r n))
  intro t
  exact charge_bound B C cw p z a b k l (c.comp (continuous_const.prodMk continuous_id)) r n

end Sweep

#print axioms Sweep.adjusted_cont
#print axioms Sweep.last_cont
#print axioms Sweep.charge_cont
#print axioms Sweep.control

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
