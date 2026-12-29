import QuantizeSupport

/-!
# Recovering an idempotent from the mixed strip products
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

lemma support_left (e : dag E = E) (h : Near (E*E) E) (a : Mass B x)
    (b : Mass (E*B) x) : Near B (E*B) := by
  have g := b.read
  rw [dag_mul,e,mul_assoc,← mul_assoc E] at g
  exact (Near.of_read b a (g.second (h.right a.limited) a.dag.limited)).symm

lemma product_close (f : Limited F₀) (a : Limited A) (p : Near A (A*(F₀*F₀)))
    (q : Near (A*B) (A*F₀)) (r : Near (A*B) B) : Near (A*A) A := by
  rw [← mul_assoc] at p
  have v := (q.right f).trans p.symm
  have w := (r.symm.right f).trans v
  exact (w.symm.left a).trans (by rw [← mul_assoc];exact v)

lemma product_trace (e : dag F₀ = F₀) (a : Limited A) (f : Limited F₀)
    (n : Near (F₀*F₀*F₀) F₀) (q : Near (A*B) (A*F₀))
    (p : Near A (A*(F₀*F₀))) (v : Near (A*A) A)
    (w : Read (dag (F₀*F₀*F₀)*(A*B)) x) : Read (A*A) x := by
  have z : dag (F₀*F₀*F₀) = F₀*F₀*F₀ := by rw [dag_mul,dag_mul,e,mul_assoc]
  rw [z] at w
  have h := (w.first n (q.symm.limited (a.mul f))).second q f
  rw [← mul_assoc] at h
  have y := h.swap
  rw [← mul_assoc] at y
  have j := (y.second v.symm (f.mul f)).swap
  rw [mul_assoc] at j
  exact j.second p.symm a

#print axioms support_left
#print axioms product_close
#print axioms product_trace

end YMCS.Marked.Quantize
