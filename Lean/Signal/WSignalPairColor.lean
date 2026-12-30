import WSignalColor
import WSignalClash
/-!
# Exact coefficient and exclusions in the ordered double exchange
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace PairSum
variable {m n o : ℕ} {d : ℕ+}
    (g : Fin m ≃ Fin (4*(n+o)) × Fin d.val)
    (i k : Fin n) (j r : Fin o) (a b : Axis)


theorem cross_twice (x y : ℝ) :
    Panel.decode (twins n o) (Panel.factor d) (Panel.labels g) 1
      (cross (Panel.labels g) (Fin.castAdd o i) (Fin.natAdd n j) x *
       cross (Panel.labels g) (Fin.castAdd o k) (Fin.natAdd n r) y) =
    if i ≠ k ∧ j ≠ r then ((3*x*y/4:ℝ) : ℂ) else 0 := by
  split
  next z =>
    rw [separated,separated,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,sum_mul,map_sum]
    simp_rw [mul_sum,map_sum,four_color _ _ _ _ _ _ _ z.1 z.2]
    simp [Axis,Complex.real_smul]
    ring
  next z =>
    apply clash
    push Not at z
    by_cases h : i = k
    · subst i
      exact Finset.not_disjoint_iff.mpr ⟨Fin.castAdd o k,by simp,by simp⟩
    rw [z h]
    exact Finset.not_disjoint_iff.mpr ⟨Fin.natAdd n r,by simp,by simp⟩

#print axioms cross_twice
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
