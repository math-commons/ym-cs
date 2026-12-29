import LoopTimeChargeNormalize
/-!
# A uniform quadratic gain for twisting angle of order inverse beta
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

lemma cosh_small {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) : Real.cosh t - 1 ≤ t^2 := by
  have h : ‖t‖ ≤ 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg a] using b
  have p := Real.norm_exp_sub_one_sub_id_le h
  have q := Real.norm_exp_sub_one_sub_id_le (x:=-t) (by simpa using h)
  simp only [norm_neg,Real.norm_eq_abs,abs_of_nonneg a] at p q
  rw [Real.cosh_eq]
  linarith [(abs_le.mp p).2,(abs_le.mp q).2]

lemma fee_select {D : ℝ} (a : 0 ≤ D) (b : D ≤ 8*β) (p : 0 < β) :
    4*fee β (D/(8*β)) - D*(D/(8*β)) ≤ -D^2/(16*β) := by
  have q := cosh_small (by positivity : 0 ≤ D/(8*β))
    ((div_le_one (by positivity : 0 < 8*β)).mpr b)
  unfold fee
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left q p.le) (by norm_num : (0:ℝ) ≤ 4)) le_rfl) ?_
  field_simp
  linarith

end Charge

#print axioms Charge.cosh_small
#print axioms Charge.fee_select

end YMCS.Torus.WilsonLoop.Time
