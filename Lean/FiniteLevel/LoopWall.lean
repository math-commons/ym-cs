import LoopSliceOperator
/-!
# Positive spatial marginals of the actual signed Wilson integral
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut Wall

variable {d : ℕ} (e : (N 2).val = twice d + 1) (l : ℕ) (β r : ℝ)

include e

theorem mass :
    capped N β l (ramp r) = ↑(∫ X, (fixed e l β r X).re ∂Plane.sides N) := by
  have h := probe_real e l β r (f:=fun _ => 1) continuous_const
  simpa only [probe,Complex.ofReal_one,one_mul,capped,inserted,admitted] using h

theorem nonnegative : 0 ≤ (capped N β l (ramp r)).re := by
  rw [mass e,Complex.ofReal_re]
  exact integral_nonneg fun _ => (fixed_real e l β r _).2

lemma integrate (f : Plane.Links N → ℂ) :
    filtered β l (ramp r) (fun U => f (Plane.links e U 0)) = probe e l β r f := by
  unfold filtered probe admitted
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  ring

lemma wall_bound {f : Plane.Links N → ℂ} (cf : Continuous f) {K : ℝ}
    (h : ∀ X, fixed e l β r X ≠ 0 → ‖f X‖ ≤ K) :
    ‖probe e l β r f‖ ≤ K * ‖capped N β l (ramp r)‖ := by
  have nn : 0 ≤ ∫ X, (fixed e l β r X).re ∂Plane.sides N :=
    integral_nonneg fun _ => (fixed_real e l β r _).2
  have c : Continuous (fun X => (fixed e l β r X).re) :=
    Complex.continuous_re.comp (fixed_cont e l β r)
  rw [mass e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn,← integral_const_mul]
  refine (probe_norm e l β r cf).trans (integral_mono
    ((cf.norm.mul c).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.mul c).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_)
  intro X
  by_cases q : fixed e l β r X = 0
  · simp [q]
  exact mul_le_mul_of_nonneg_right (h X q) (fixed_real e l β r X).2

lemma normalized {f : Plane.Links N → ℂ} (cf : Continuous f) {K : ℝ} (k : 0 ≤ K)
    (h : ∀ X, fixed e l β r X ≠ 0 → ‖f X‖ ≤ K) :
    ‖regular β l r (fun U => f (Plane.links e U 0))‖ ≤ K := by
  rw [regular,integrate e l β r f,norm_div]
  by_cases q : capped N β l (ramp r) = 0
  · simpa [q] using k
  exact (div_le_iff₀ (norm_pos_iff.mpr q)).mpr (wall_bound e l β r cf h)

theorem Spatial.bound_signed (C : Spatial N) : ‖regular β l r C.value‖ ≤ 1 := by
  have f := normalized e l β r C.cont zero_le_one (fun _ _ => C.bound _)
  simpa only [C.actual] using f

#print axioms mass
#print axioms nonnegative
#print axioms integrate
#print axioms wall_bound
#print axioms normalized
#print axioms Spatial.bound_signed

end YMCS.Torus.WilsonLoop
