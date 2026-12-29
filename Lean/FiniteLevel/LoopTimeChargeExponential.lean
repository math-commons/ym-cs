import LoopTimeChargeRate
/-!
# Quadratic charge suppression on a winding temporal line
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

theorem exponential (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ)
    {x y : Base N} (a : x ≠ y) (h : y.2 = x.2)
    (l : 2*k ≤ m) (s : (m:ℝ)-2*k ≤ 8*β) :
    0 ≤ measured e β k (chargedPair x y m) ∧
    ‖measured e β k (chargedPair x y m)‖ ≤
      Real.exp (-((m:ℝ)-2*k)^2/16 * ((n+1)/β)) := by
  have q : 0 < β := lt_of_lt_of_le zero_lt_one p
  have v : (0:ℝ) ≤ (m:ℝ)-2*k := sub_nonneg.mpr (by exact_mod_cast l)
  have z := pair_decay e d p k m a h (div_nonneg v (by positivity : 0 ≤ 8*β))
  refine ⟨z.1,z.2.trans (Real.exp_le_exp.mpr ?_)⟩
  exact (mul_le_mul_of_nonneg_right (fee_select v s q) (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq
    (by ring)

end Charge

#print axioms Charge.exponential

end YMCS.Torus.WilsonLoop.Time
