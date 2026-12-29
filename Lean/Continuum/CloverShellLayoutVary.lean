import CloverShellLayoutGauge
/-! Vary the total transfer length while keeping an arbitrary insertion and the transverse sides fixed. -/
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

theorem vary_trace [Nonempty I] (F : Cut.Frame T) (p : 0 < ρ) (h : 0 < w)
    (q : (T^w).trace.re = ρ^w) (a : 2*w ≤ m) (A : Mat I) (d l : ℕ)
    (y : 0 < X) (z : 0 < Y) (g : (T^(m+l)).trace = (X:ℂ))
    (k : (T^(m+d+l)).trace = (Y:ℂ)) :
    (w:ℝ)*‖(A*T^m).trace / (X:ℂ) - (A*T^(m+d)).trace / (Y:ℂ)‖ *
      ‖(Y:ℂ) / (ρ:ℂ)^(m+d+l)‖ ≤
      (‖A‖/ρ^l + ‖(A*T^m).trace / (X:ℂ)‖) * d := by
  have e := empty_modulus F p h q (a.trans (Nat.le_add_right m l)) d
  rw [g,show m+l+d=m+d+l by omega,k] at e
  refine quotient_difference ?_ e
  rw [trace_quotient _ _ _ y,trace_quotient _ _ _ z]
  exact marked_scale F p h q a A d l

end Unpaired

end YMCS.Marked.Shell
end
