import TwinSignal
/-!
# The simultaneous left action preserves total squared signal
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

lemma invariance (G X Y : Field N) (n : ℕ) :
    overlap n (G*X*(G*Y)⁻¹) = overlap n (X*Y⁻¹) := by
  simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_inv_cancel, mul_one,
    inv_mul_cancel_right] using invariant G Y (X*Y⁻¹) n

theorem rotate (e : Measurable T) (I : Laws M) (G : Field N) (n : ℕ) :
    cost n (fun X => G*T X) I = cost n T I := by
  apply Complex.ofReal_injective
  rw [← square (T:=fun X => G*T X) (measurable_const.mul e),← square e]
  simp only [pair,invariance]

lemma initial (p : Preserves T) (d : EvenBox N) (β : ℝ) (k : ℤ) (n : ℕ) :
    cost n T (Laws.start M β k) ≤ ‖Z M β k‖^2 := by
  have q : pair n T (Laws.start M β k) =
      Observed.two (radial n) T β k (fun _ : Place N => true) := by
    simp only [pair,Observed.two,Laws.start,all,linked,↓reduceIte,radial,overlap,
      Pi.mul_apply,Pi.inv_apply,both]
  rw [square p.1.measurable] at q
  have a := (Complex.re_le_norm _).trans (Observed.products (radial n) T β k p d (fun _ => true))
  rwa [← q,Complex.ofReal_re] at a

lemma as_energy (n : ℕ) (I : Laws M) : cost n id I = energy n I := rfl

#print axioms initial
#print axioms rotate

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
