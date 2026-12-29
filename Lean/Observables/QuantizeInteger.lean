import QuantizeProduct

/-!
# Integer test for a scalar summand from three lengths and mixed strip readings
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Quantize
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

variable {ι : ℕ → Type} [∀ i, Fintype (ι i)]
variable {A B C D E F₀ : Chain ι}

theorem integer (e : dag F₀ = F₀)
    (f : Mass F₀ y) (j : Mass (F₀*F₀) y) (k : Mass (F₀*F₀*F₀) y)
    (a : Mass A x) (b : Mass B x)
    (d : Mass (A*B) x) (s : Mass (A*F₀) x) (t : Mass (F₀*F₀*B) x)
    (v : Read (dag (A*F₀)*(A*B)) x) (u : Read (dag (F₀*F₀*B)*(A*B)) x)
    (w : Read (dag (F₀*F₀*F₀)*(A*B)) x) : ∃ n : ℕ, (n:ℝ) = x := by
  have n := blank_near e f j k
  have q := Near.of_read d s v
  have p := support_right e n a s
  have z : Near ((F₀*F₀)*(F₀*F₀)) (F₀*F₀) := by
    rw [← mul_assoc]
    exact n.right f.limited
  have c := support_left (by rw [dag_mul,e]) z b t
  have g := product_close f.limited a.limited p q ((Near.of_read d t u).trans c.symm)
  exact idempotent_rank a g (product_trace e a.limited f.limited n q p g w)

#print axioms integer

end YMCS.Marked.Quantize
