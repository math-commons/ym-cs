import CloverShellChargeAxes
import CloverShellChess
/-! Signed chess on arbitrary rectangles. The terminal probe is a common aligned cube, with no determinant norm comparison in the three changes of length. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical MatrixOrder ComplexOrder
open Matrix Torus.Bridge Torus.Bridge.Plane Torus.Bridge.Chart Torus.Bridge.Strip
open Torus.Vacuum Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open YMCS.StripPrice YMCS.StripPrice.Cut
namespace Unpaired
variable {i r j l s m d b : ℕ} {f : Probe}
variable {I J : Type} [Fintype I] [Fintype J]

def expense (β : ℝ) (k : ℤ) (s m d r i : ℕ) :=
  let u := span r i
  penalty β k s u u u + ((2*i:ℕ):ℝ) *
    (penalty β k m u s u + ((2*i:ℕ):ℝ) * penalty β k d u m s)

theorem signed_chess (p : 0 ≤ β) (k : ℤ) (h : 0 < i) (z : ∀ j, block r j f)
    (hs : span r i ≤ s) (hm : span r i ≤ m) (hd : span r i ≤ d) :
    readout β k (dim s m d) f ^ ((2*i)^3) ≤
      readout β k (board r i) (fill r i f) * Real.exp (expense β k s m d r i) := by
  have t := span_large r h
  have a := shorten_one p k h (z 1) hd (t.trans hm) (t.trans hs)
  have b := shorten_zero p k h ((z 0).next (by decide : (1 : Axis) ≠ 0) i) hm (t.trans hs) t
  have c := signed_step p k h (((z 2).next (by decide : (1 : Axis) ≠ 2) i).next
    (by decide : (0 : Axis) ≠ 2) i) hs t t
  rw [show (2*i)^3 = (2*i)*(2*i)*(2*i) by ring]
  exact chain (readout_nn _ _ _ _) _ _ (chain (readout_nn _ _ _ _) _ _ a b) c

lemma self_penalty (β : ℝ) (k : ℤ) (a b : ℕ) (h : 0 < s) : penalty β k s s a b = 0 := by
  rw [penalty,resizeLog,div_self (by positivity),one_mul,sub_self]

theorem aligned_signed (p : 0 ≤ β) (k : ℤ) (h : 0 < i) (z : ∀ j, block r j f) :
    readout β k (board r i) f ^ ((2*i)^3) ≤ readout β k (board r i) (fill r i f) := by
  have q := signed_chess p k h z le_rfl le_rfl le_rfl
  have u : 0 < span r i := by unfold span; positivity
  simpa only [board,expense,self_penalty _ _ _ _ u,mul_zero,add_zero,Real.exp_zero,mul_one] using q

end Unpaired

end YMCS.Marked.Shell
end
