import ForceHyperbolic
/-!
# Exact rescaling of the analytic shift at a complex Laplace argument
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {R β : ℝ} {w : ℂ}

def wick (β : ℝ) (w : ℂ) := -Complex.I*w/(√β:ℝ)
def drift (β : ℝ) (w : ℂ) := (β:ℂ)*(Complex.cosh (wick β w)-1)
def speed (β : ℝ) (w : ℂ) := (β:ℂ)*Complex.I*Complex.sinh (wick β w)

lemma wick_size (p : 0 < β) (w : ℂ) :
    ‖wick β w‖ = ‖w‖ / √β := by
  rw [wick,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr p)]

lemma wick_le (r : 1 ≤ R) (b : R^2 ≤ β) (h : ‖w‖ ≤ R) : ‖wick β w‖ ≤ 1 := by
  have p : 0 < β := (by positivity : 0 < R^2).trans_le b
  rw [wick_size p,div_le_one (Real.sqrt_pos.mpr p)]
  exact h.trans ((Real.le_sqrt (by linarith) p.le).mpr b)

lemma wick_linear (p : 0 < β) (w : ℂ) :
    (β:ℂ)*Complex.I*wick β w = w * (√β:ℝ) := by
  have v : ((√β:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p).ne'
  rw [wick,← mul_div_assoc,div_eq_iff v,mul_assoc w,← sq,← Complex.ofReal_pow,Real.sq_sqrt p.le]
  ring_nf
  simp [Complex.I_sq]

lemma wick_quadratic (p : 0 < β) (w : ℂ) :
    (β:ℂ)*(wick β w)^2 = -w^2 := by
  rw [wick,div_pow,← Complex.ofReal_pow,Real.sq_sqrt p.le,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),mul_pow,neg_sq,Complex.I_sq,neg_one_mul]

lemma scaled_sq (p : 0 < β) (w : ℂ) : β*‖wick β w‖^2 = ‖w‖^2 := by
  rw [wick_size p,div_pow,Real.sq_sqrt p.le,mul_div_cancel₀ _ p.ne']

#print axioms wick_le
#print axioms wick_linear
#print axioms wick_quadratic
#print axioms scaled_sq

end Pulse
end YMCS.Torus.WilsonLoop.Time
