import CloverShellLayoutModulus
/-! Subtract two normalized expectations before taking the modulus to remove the bulk partition factor. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {w l h : ℕ} {ρ X Y : ℝ}
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {T A : Mat I}
open Torus.Bridge

lemma quotient_difference {a b s t : ℂ}
    (h : (w:ℝ) * ‖a*s-b*t‖ ≤ C*d) (g : (w:ℝ) * ‖s-t‖ ≤ d) :
    (w:ℝ)*‖a-b‖ * ‖t‖ ≤ (C+‖a‖)*d := by
  rw [mul_assoc,← norm_mul,show (a-b)*t = (a*s-b*t)-a*(s-t) by ring]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ (w:ℝ))).trans ?_
  rw [norm_mul,mul_add,mul_left_comm (w:ℝ) ‖a‖,add_mul]
  exact add_le_add h (mul_le_mul_of_nonneg_left g (norm_nonneg _))

lemma marked_scale (F : Cut.Frame T) (p : 0 < ρ) (h : 0 < w)
    (q : (T^w).trace.re = ρ^w) (a : 2*w ≤ m) (A : Mat I) (d l : ℕ) :
    (w:ℝ) * ‖(A*T^m).trace / (ρ:ℂ)^(m+l) - (A*T^(m+d)).trace / (ρ:ℂ)^(m+d+l)‖ ≤
      (‖A‖ / ρ^l) * d := by
  rw [pow_add (ρ:ℂ) m l,pow_add (ρ:ℂ) (m+d) l,← div_div,← div_div,← sub_div,
    norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg p.le,← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (marked_modulus F p h q a A d) (by positivity)

end Unpaired

end YMCS.Marked.Shell
end
