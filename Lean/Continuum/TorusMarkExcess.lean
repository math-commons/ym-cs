import TorusMarkMajorant
/-! The geometric mean preserves the full exponential decay rate on a single exceptional face. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}

lemma per_face (g : 0 ≤ β) (k : ℤ) (e : Site N × Axis) (z : 0 ≤ P)
    (h : probability (Torus.gauge β) e s ≤ P) (v : probability (paired β k) e s ≤ P) :
    absolute β k (excess e s) ≤ P * majorant N β k := by
  obtain ⟨a,b⟩ := both_positive g k N
  have t := (div_le_iff₀ a).mp h
  have r := (div_le_iff₀ b).mp v
  refine le_of_sq_le_sq ?_ (mul_nonneg z (Real.sqrt_nonneg _))
  refine (absolute_pair β k _).trans ?_
  refine (mul_le_mul t r (integral_nonneg (fun U => paired_nonneg β k U))
    (mul_nonneg z a.le)).trans_eq ?_
  rw [majorant,mul_pow,Real.sq_sqrt (mul_pos a b).le]
  ring

def outside (N : Shape) (s : ℝ) := ⋃ e : Site N × Axis, excess e s

lemma measurable_excess (e : Site N × Axis) (s : ℝ) : MeasurableSet (excess e s) :=
  measurableSet_lt measurable_const
    (Vacuum.defect_continuous.comp (face_continuous _ _ _)).measurable

lemma outside_meas (N : Shape) (s : ℝ) : MeasurableSet (outside N s) :=
  MeasurableSet.iUnion fun e => measurable_excess e s

end YMCS.Marked.Stencil
end
