import CellReadouts
import StripBoxes
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Plane
variable {N : Shape} {n : ℕ}

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {F : AllMat (Row N) → WilsonSlice.Mat J}

open YMCS.StripPrice.Cut
def length (t : ℕ) : ℕ+ := ⟨max 1 t,by omega⟩
def dim (s a b : ℕ) : Shape := ![length a, length b, length s]
abbrev cost (β : ℝ) (K : ℤ) (j s a b : ℕ) (f : Probe) :=
  price β K j (dim s a b) f

def Panel (β : ℝ) (K : ℤ) (j a b : ℕ) (H : Heat) :=
  (∀ s : ℕ, 0 < s → trace (H.T^s) = (cost β K j s a b .empty : ℂ)) ∧
  ∀ (r : ℕ) (f : Probe), block r 2 f →
  ∃ A : WilsonSlice.Mat H.J,
    (∀ s : ℕ, r+1 < s →
      trace (A * H.T^(s-(r+1))) = (cost β K j s a b f : ℂ)) ∧
    ∀ i : ℕ, 0 < i → sewn A i = cost β K j (2*i*(r+1)) a b (expand r 2 i f)

lemma height (a b : ℕ) {s : ℕ} (h : 0 < s) : (dim s a b 2).val = s :=
  max_eq_right h


set_option maxHeartbeats 500000 in
theorem panel_exists (p : 0 ≤ β) (K : ℤ) (j a b : ℕ) :
    ∃ H : Heat, Panel β K j a b H := by
  let D := dim 1 a b
  obtain ⟨J,j₀,F,h⟩ := copies (Space (Row D)) K.natAbs
  obtain ⟨I,i₀,⟨T⟩⟩ := choose_gate (model (N := D) p j h)
  refine ⟨⟨I,i₀,inferInstance,T.heat (sides D),T.positive⟩,?_,?_⟩
  · rintro (_|n) q
    · omega
    exact pure_trace (height a b q) (p := p) (h := h) T
  intro r f z
  refine ⟨T.value (sides D) (probe D r f),?_,?_⟩
  · rintro (_|n) q
    · omega
    have q₀ : 0 < n+1 := by omega
    rw [Nat.succ_sub_succ_eq_sub]
    exact marked_trace (height a b q₀) (p := p) (h := h) T z (by omega)
  intro i q
  let s := 2*i*(r+1)
  have u : 0 < s := by unfold s; positivity
  have m : s-1+1 = s := Nat.sub_add_cancel u
  have e : (dim s a b 2).val = s-1+1 := (height a b u).trans m.symm
  exact congrArg Complex.re (tiled_trace e (p := p) (h := h) T z q m)

end Chart

end Bridge

end
end YMCS.Torus
