import LoopTimeQuadratic
/-!
# One-sided physical-time averages converge to the propagating component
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

variable [CompleteSpace E]

def traceOrbit (x : E) (t : ℝ) : support A :=
  (reduced A).T t.toNNReal (project A x)

lemma orbit_on_half_line (x : E) (t : ℝ≥0) :
    traceOrbit A x t = (reduced A).T t (project A x) := by
  rw [traceOrbit,Real.toNNReal_coe]

lemma orbit_in_full (x : E) {t : ℝ} (p : 0 < t) :
    (traceOrbit A x t:E) = A.T t.toNNReal x := by
  rw [traceOrbit,reduced_apply,propagate_project A (Real.toNNReal_pos.mpr p)]

lemma orbit_regularity (x : E) : Continuous (traceOrbit A x) :=
  (strong A (project A x)).comp (by fun_prop : Continuous Real.toNNReal)

def primitive (x : E) (r : ℝ) : support A := ∫ t in 0..r, traceOrbit A x t

lemma zero_primitive (x : E) : primitive A x 0 = 0 := by simp [primitive]

lemma primitive_derivative (x : E) (r : ℝ) :
    HasDerivAt (primitive A x) (traceOrbit A x r) r := by
  have h := orbit_regularity A x
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma primitive_bound (x : E) (r : ℝ≥0) :
    ‖primitive A x r‖ ≤ ‖project A x‖ * (r:ℝ) := by
  simpa only [primitive,sub_zero,abs_of_nonneg (NNReal.coe_nonneg r)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (r:ℝ)) (C := ‖project A x‖) (f := traceOrbit A x)
      fun t _ => (reduced A).contract _ _)

/-- The normalized average is zero at width zero by convention. -/
def average (r : ℝ≥0) (x : E) : support A := (r:ℝ)⁻¹ • primitive A x r

lemma average_short (r : ℝ≥0) (x : E) : ‖average A r x‖ ≤ ‖project A x‖ := by
  by_cases p : r = 0
  · simp [average,p]
  have e : 0 < (r:ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero p)
  rw [average,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr e),inv_mul_le_iff₀ e,mul_comm]
  exact primitive_bound A x r

lemma down_coe : Tendsto NNReal.toReal (𝓝[>] (0:ℝ≥0)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(NNReal.continuous_coe.tendsto 0).mono_left
    nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t h
  exact NNReal.coe_pos.mpr h

theorem average_limit (x : E) :
    Tendsto (fun r => average A r x) (𝓝[>] 0) (𝓝 (project A x)) := by
  have h := ((primitive_derivative A x 0).tendsto_slope_zero_right).comp down_coe
  simpa only [average,Function.comp_def,zero_add,zero_primitive,sub_zero,traceOrbit,
    Real.toNNReal_zero,(reduced A).start] using h

end Transfer

#print axioms Transfer.orbit_on_half_line
#print axioms Transfer.orbit_in_full
#print axioms Transfer.orbit_regularity
#print axioms Transfer.zero_primitive
#print axioms Transfer.primitive_derivative
#print axioms Transfer.primitive_bound
#print axioms Transfer.average_short
#print axioms Transfer.down_coe
#print axioms Transfer.average_limit

end YMCS.Torus.WilsonLoop.Time
