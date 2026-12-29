import CloverShellLayoutPowers
/-! Normalize the positive spectrum by the empty trace at a shorter length. -/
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

lemma heat_prob (F : Cut.Frame T) (p : 0 < ρ) (q : (T^w).trace.re = ρ^w) :
    ∑ j, (F.e j/ρ)^w = 1 := by
  rw [F.trace,Complex.ofReal_re] at q
  simp only [div_pow,← sum_div,q,div_self (pow_pos p w).ne']

lemma heat_unit (F : Cut.Frame T) (p : 0 < ρ) (h : 0 < w)
    (q : (T^w).trace.re = ρ^w) (j : I) : F.e j / ρ ≤ 1 := by
  apply le_of_pow_le_pow_left₀ h.ne' zero_le_one
  rw [one_pow,← heat_prob F p q]
  exact single_le_sum (f:=fun x => (F.e x/ρ)^w)
    (fun x _ => pow_nonneg (div_nonneg (F.nn x) p.le) _) (mem_univ j)

lemma heat_sum (F : Cut.Frame T) (A : Mat I) (m : ℕ) (ρ : ℝ) :
    (A*T^m).trace / (ρ:ℂ)^m = ∑ j, (F.Uᴴ*A*F.U) j j * (((F.e j/ρ)^m:ℝ):ℂ) := by
  rw [read_trace F,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [div_pow,Complex.ofReal_div,Complex.ofReal_pow ρ,← mul_div_assoc]

end Unpaired

end YMCS.Marked.Shell
end
