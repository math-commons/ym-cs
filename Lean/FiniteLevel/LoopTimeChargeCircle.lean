import LoopTimeChargeRectify
/-!
# A constant twist between all slices survives integration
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {X G : Type} [Group X] [Group G]
    [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [SecondCountableTopology X]
    {α : G →* X} {Q : X → Matrix I J ℂ}

variable [DecidableEq I] {n : ℕ} (S : Mat I)


def circle (α : G →* X) (Q : X → Matrix I J ℂ) (g : G) (x : Fin (n+1) → X) :=
  panel α Q g (x 0) *
    (rprod (fun i : Fin n => S * panel α Q 1 (x i.succ)) * S)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma circle_cont (a : Continuous Q) (α : G →* X) (g : G) :
    Continuous (circle (n:=n) S α Q g) := by
  unfold circle
  refine ((panel_cont a _ _).comp (continuous_apply _)).matrix_mul
    ((rprod_cont.comp (continuous_pi fun i => ?_)).matrix_mul continuous_const)
  exact continuous_const.matrix_mul ((panel_cont a _ _).comp (continuous_apply _))

lemma circle_average (a : Continuous Q) (α : G →* X) (g : G) (n : ℕ) :
    (∫ x, circle S α Q g x ∂(iid μ (n+1))) =
      step μ α Q g * chain (step μ α Q 1) S n := by
  let B (x : X) := S * panel α Q 1 x
  have b : Continuous B := continuous_const.matrix_mul (panel_cont a _ _)
  rw [head μ (circle_cont S a _ _)]
  simp only [circle,Fin.cons_zero,Fin.cons_succ]
  have t (w : Mat I) : (∫ x, w * (rprod (fun i => B (x i)) * S) ∂(iid μ n)) =
      w * chain (step μ α Q 1) S n := by
    rw [left _ _ ((row_cont b).matrix_mul continuous_const),right _ _ (row_cont b),row_mean _ b]
    unfold B
    rw [left _ _ (panel_cont a _ _)]
    rfl
  simp_rw [show ∀ z, S * panel α Q 1 z = B z from fun z => rfl,t]
  exact right μ _ (panel_cont a _ _)

end Charge

#print axioms Charge.circle_cont
#print axioms Charge.circle_average

end YMCS.Torus.WilsonLoop.Time
