import RoughWilson
/-!
# High and retained link suppression for the unintegrated signed density
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Vacuum (defect)


open Decimation

def margin (β : ℝ) (k : ℤ) := β - k.natAbs * curvatureCost

def reserve (N : Shape) (k : ℤ) (m : ℝ) :=
  ‖determinant k (1:Field N)‖ * exp (k.natAbs * winding N m)

lemma reserve_nn (N : Shape) (k : ℤ) (m : ℝ) : 0 ≤ reserve N k m :=
  mul_nonneg (norm_nonneg _) (exp_pos _).le

theorem bare_density (U : Field N) {m : ℝ} (h : ∀ a, m ≤ ((N a).val:ℝ)) (β : ℝ) (k : ℤ) :
    ‖density β k U‖ ≤ reserve N k m * exp (-(margin β k * energy U)) := by
  rw [density,norm_mul,Complex.norm_real,Real.norm_eq_abs,Torus.gauge,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (rough_level U h k) (exp_pos _).le).trans ?_
  rw [reserve,mul_assoc,mul_left_comm,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by unfold margin; congr 2; ring)

def penalty (V : High N) (s : ℝ) := exp (-(s * high (Decimation.pad V)))

theorem joint (Q : Field N) (V : High N) {m β s : ℝ} {k : ℤ}
    (h : ∀ a, m ≤ (((Decimation.twice N) a).val:ℝ))
    (p : 0 ≤ s) (v : 3*s ≤ margin β k) :
    ‖density β k (expand Q V)‖ ≤
      reserve (Decimation.twice N) k m * Torus.gauge s Q * penalty V s := by
  refine (bare_density _ h _ _).trans ?_
  rw [penalty,Torus.gauge,mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (reserve_nn _ _ _)
  have a := mul_le_mul_of_nonneg_left (Decimation.lower Q (Decimation.pad V)) p
  have b := mul_le_mul_of_nonneg_right v (energy_nonneg (planted Q (Decimation.pad V)))
  rw [expand]
  linarith

end LocalDet

#print axioms LocalDet.reserve_nn
#print axioms LocalDet.bare_density
#print axioms LocalDet.joint

end FiveBox
end YMCS.Marked.FiniteLevel
