import LevelGroupMulti
/-!
# Regrouping an absolutely summable family into homogeneous degree fibers
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Group
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
variable (T : Words ι α) (c : α → ℂ)
abbrev fiber (n : ℕ) := {a : α | T.d a = n}

def expansion : FormalMultilinearSeries ℂ (Vec ι) ℂ :=
  fun n => ∑' a : fiber T n, multi T c a.val (n:=n) a.property

variable (h : Summable (fun a => ‖c a‖))
include h

lemma converges : Summable (fun n => ‖expansion T c n‖) := by
  have x := h.hasSum.tsum_fiberwise T.d
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) ?_ x.summable
  intro n
  exact tsum_of_norm_bounded (h.subtype (· ∈ fiber T n)).hasSum (fun _ => multi_le _ _ _ _)

lemma multi_sum (n : ℕ) : Summable (fun a : fiber T n =>
    multi T c a.val (n:=n) a.property) :=
  (h.subtype (· ∈ fiber T n)).of_norm_bounded fun _ => multi_le _ _ _ _

#print axioms converges
#print axioms multi_sum

end Group

end YMCS.Level.PureGuard
