import CloverShellLayoutSpectrum
/-! A first-difference estimate for every marked trace with a long empty gap. The time increment can be one. -/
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

theorem marked_modulus (F : Cut.Frame T) (p : 0 < ρ) (h : 0 < w)
    (q : (T^w).trace.re = ρ^w) (a : 2*w ≤ m) (A : Mat I) (d : ℕ) :
    (w:ℝ) * ‖(A*T^m).trace / (ρ:ℂ)^m - (A*T^(m+d)).trace / (ρ:ℂ)^(m+d)‖ ≤
      ‖A‖ * d := by
  rw [heat_sum F,heat_sum F,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg w)).trans ?_
  conv_rhs => rw [← mul_one (‖A‖ * (d:ℝ)),← heat_prob F p q]
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have b := entry_op (F.Uᴴ * A * F.U) j j
  rw [CStarRing.norm_mul_mem_unitary _ (frame_unit F),
    CStarRing.norm_mem_unitary_mul _ (frame_star F)] at b
  have u := heat_modulus (div_nonneg (F.nn j) p.le) (heat_unit F p h q j) a d
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_left_comm, mul_assoc ‖A‖]
  exact mul_le_mul b u (by positivity) (norm_nonneg _)

theorem empty_modulus [Nonempty I] (F : Cut.Frame T) (p : 0 < ρ) (h : 0 < w)
    (q : (T^w).trace.re = ρ^w) (a : 2*w ≤ m) (d : ℕ) :
    (w:ℝ) * ‖(T^m).trace / (ρ:ℂ)^m - (T^(m+d)).trace / (ρ:ℂ)^(m+d)‖ ≤ d := by
  simpa using marked_modulus F p h q a 1 d

end Unpaired

end YMCS.Marked.Shell
end
