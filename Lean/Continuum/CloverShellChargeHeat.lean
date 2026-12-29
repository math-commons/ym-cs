import CloverShellChargePanel
/-! A common positive transfer matrix represents the unpaired partition function, the complex local insertion and every even sewing. -/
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

def SignedPanel (β : ℝ) (l j a b : ℕ) (H : Heat) :=
  (∀ s : ℕ, 0 < s → trace (H.T^s) = (Chart.signedSum β l j (dim s a b) : ℂ)) ∧
  ∀ (r : ℕ) (f : Probe), block r 2 f →
  ∃ A : WilsonSlice.Mat H.J,
    (∀ s : ℕ, r+1 < s →
      trace (A * H.T^(s-(r+1))) = rawZ β l j (dim s a b) f) ∧
    ∀ i : ℕ, 0 < i → sewn A i = (rawZ β l j (dim (2*i*(r+1)) a b) (expand r 2 i f)).re

set_option maxHeartbeats 500000 in
theorem heat_exists (p : 0 ≤ β) (l j a b : ℕ) :
    ∃ H : Heat, SignedPanel β l j a b H := by
  let D := dim 1 a b
  obtain ⟨J,f,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,u,⟨T⟩⟩ := choose_gate (Plane.model (N := D) p j h)
  refine ⟨⟨I,u,inferInstance,T.heat (sides D),T.positive⟩,?_,?_⟩
  · rintro (_|n) q
    · omega
    obtain ⟨z,w,_⟩ := trace_lower p j l (dim (n+1) a b)
    rw [Chart.signedSum,w,Complex.ofReal_re,← w,Plane.charged (Chart.height a b q) p j h]
    exact T.trace_powers n
  intro r f z
  refine ⟨T.value (sides D) (Chart.probe D r f),?_,?_⟩
  · rintro (_|n) q
    · omega
    have q₀ : 0 < n+1 := by omega
    rw [Nat.succ_sub_succ_eq_sub]
    exact marked_charge (Chart.height a b q₀) (p := p) (h := h) T z (by omega)
  intro i q
  let s := 2*i*(r+1)
  have u : 0 < s := by unfold s; positivity
  have m : s-1+1 = s := Nat.sub_add_cancel u
  have e : (dim s a b 2).val = s-1+1 := (Chart.height a b u).trans m.symm
  exact congrArg Complex.re (tiled_charge e (p := p) (h := h) T z q m)

end Unpaired

end YMCS.Marked.Shell
end
