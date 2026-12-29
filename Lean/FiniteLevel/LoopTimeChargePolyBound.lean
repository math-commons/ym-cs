import LoopTimeChargeFacePoly
/-!
# Domination on a fixed complex contour for finite plaquette polynomials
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

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

lemma poly_bound (p : 0 ≤ β) (j : ℕ) {u : ℂ} {C : ℝ} (h : ‖u‖ ≤ C) :
    ‖facePoly β j u‖ ≤ Real.exp (β * (1+C)) := by
  have q : 0 ≤ C := (norm_nonneg _).trans h
  rw [facePoly,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_pow]
  refine le_trans (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith))) ?_
  have a : ‖1 + β*(1+u)/(j:ℂ)‖ ≤ Real.exp (β*(1+C)/j) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,
      Complex.norm_natCast]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [add_comm 1]
    gcongr
    simpa using (norm_add_le (1:ℂ) u).trans (add_le_add le_rfl h)
  refine (pow_le_pow_left₀ (norm_nonneg _) a j).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  by_cases e : j = 0
  · simp [e]
    positivity
  rw [mul_div_cancel₀ _ (by exact_mod_cast e)]

end Charge

#print axioms Charge.poly_bound

end YMCS.Torus.WilsonLoop.Time
