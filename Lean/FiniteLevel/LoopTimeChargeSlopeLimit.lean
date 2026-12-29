import LoopTimeChargeDifferentiation
/-!
# The physical determinant current is the limit of the polynomial transfer currents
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

variable (e : (N 2).val = n+1)

variable {x : Base N} (f : Probe x m)

lemma integrate_physical (p : 0 ≤ β) {F : Sample N → ℂ} (u : Continuous F) :
    Tendsto (fun j => ∫ b, (polynomial β j b.1:ℂ)*F b ∂lawSample N)
      atTop (𝓝 (∫ b, (Torus.gauge β b.1:ℂ)*F b ∂lawSample N)) := by
  apply tendsto_integral_of_dominated_convergence (bound:=fun b => ‖F b‖)
  · exact fun j => ((Complex.continuous_ofReal.comp
      ((polynomial_cont β j).comp continuous_fst)).mul u).aestronglyMeasurable
  · exact u.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro j
    refine Eventually.of_forall fun b => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (polynomial_pos p _ _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound p _ _)
  exact Eventually.of_forall fun b =>
    ((Complex.continuous_ofReal.tendsto _).comp
      (Vacuum.Forest.Coupling.polynomial_limit β b.1)).mul_const _

lemma direct_limit (p : 0 ≤ β) (k : ℕ) (z : ℂ) :
    Tendsto (fun j => polyDirect e f β j k z) atTop (𝓝 (exactDirect e f β k z)) :=
  integrate_physical p ((current_sep e f k).cont z)

lemma slope_limit (p : 0 ≤ β) (k : ℕ) :
    Tendsto (fun j => deriv (polyDirect e f β j k) 0) atTop (𝓝 (deriv (exactDirect e f β k) 0)) := by
  have s := current_sep e f k
  have y (j : ℕ) := s.weighted_deriv (lawSample N)
    (Complex.continuous_ofReal.comp ((polynomial_cont β j).comp continuous_fst))
  have b := s.weighted_deriv (lawSample N)
    (Complex.continuous_ofReal.comp ((gauge_continuous β).comp continuous_fst))
  have a := integrate_physical p s.cont_deriv
  have z : deriv (exactDirect e f β k) 0 = _ := b.deriv
  rw [z]
  exact a.congr (fun j => (y j).deriv.symm)

end Charge

#print axioms Charge.integrate_physical
#print axioms Charge.direct_limit
#print axioms Charge.slope_limit

end YMCS.Torus.WilsonLoop.Time
