import LoopMarkedPrimitive

/-!
# Leading difference of actual coefficient logarithms under deletion
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} {d : (α →₀ ℕ) → ℕ}
    {v w : YMCS.Evaluation.Value (α →₀ ℕ)} {n : ℕ}
    (add : ∀ i j, d (i+j) = d i + d j) (zero : d 0 = 0)
    {X Y : Taylor α} {z u : ℂ}

open scoped Ring
include add zero

theorem deletion_change (h : Coincide d v w n X) (k : Coincide d v w (n+1) Y)
    (u : IsUnit Y) (xv : sample d v 0 X = 1) (xw : sample d w 0 X = 1)
    (yv : sample d v 0 Y = 1) (yw : sample d w 0 Y = 1)
    (c : Summable (fun i : ℕ => ‖(X * Y⁻¹ʳ - 1)^(i+1)‖ / (i+1:ℝ))) :
    let L := YMCS.ArrayLog.series (X * Y⁻¹ʳ - 1)
    Coincide d v w n L ∧ change d v w n L = change d v w n X := by
  have a (f : YMCS.Evaluation.Value (α →₀ ℕ))
      (fx : sample d f 0 X = 1) (fy : sample d f 0 Y = 1) :
      sample d f 0 (X * Y⁻¹ʳ - 1) = 0 := by
    have e := congrArg (sample d f 0) (Ring.mul_inverse_cancel _ u)
    rw [sample_product _ _ _ add,sample_one _ _ _ zero] at e
    simp [fy] at e
    rw [map_sub,sample_product _ _ _ add,sample_one _ _ _ zero]
    simp [fx,e]
  obtain ⟨g,t⟩ := quotient add zero h k u yw
  have b := @log_change α d v w n add zero (X * Y⁻¹ʳ - 1) g (a v xv yv) (a w xw yw) c
  refine ⟨?_,(b le_rfl).trans t⟩
  intro j hj
  refine sub_eq_zero.mp ?_
  rw [← changed,b hj.le,changed,g j hj,sub_self]

#print axioms deletion_change
end YMCS.Torus.WilsonLoop.Marked.High

