import QuantizeAverage

/-!
# The blank strip acts as a projection after squaring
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

lemma dag_mul (A B : Chain ι) : dag (A*B) = dag B * dag A := by
  funext i
  exact Matrix.conjTranspose_mul _ _

lemma Read.mass (h : Read (dag A*A) x) : Mass A x := by
  simpa only [Mass,hs,LengthChange.gram,Read,dag,Pi.mul_apply] using h

lemma blank_near (e : dag F₀ = F₀) (a : Mass F₀ x) (b : Mass (F₀*F₀) x)
    (c : Mass (F₀*F₀*F₀) x) : Near (F₀*F₀*F₀) F₀ := by
  apply Near.of_read c a
  have h := b.read
  rw [dag_mul,e] at h
  simpa only [e,mul_assoc] using h

lemma support_right (e : dag F₀ = F₀) (h : Near (F₀*F₀*F₀) F₀) (a : Mass A x)
    (b : Mass (A*F₀) x) : Near A (A*(F₀*F₀)) := by
  have g := b.read
  rw [dag_mul,e] at g
  have t : Read (dag A*(A*(F₀*F₀))) x := by
    rw [← mul_assoc A,← mul_assoc]
    simpa only [mul_assoc] using (show Read ((dag A*(A*F₀))*F₀) x from
      (show Read (F₀*(dag A*(A*F₀))) x by rwa [← mul_assoc]).swap)
  have z : Near (A*F₀*F₀*F₀) (A*F₀) := by
    simpa only [mul_assoc] using h.left a.limited
  have w := b.read.second z.symm b.dag.limited
  rw [dag_mul,e] at w
  have k : Read (dag (A*(F₀*F₀))*(A*(F₀*F₀))) x := by
    rw [dag_mul,dag_mul,e]
    have u := (show Read ((F₀*(dag A*(A*F₀*F₀)))*F₀) x by simpa only [mul_assoc] using w).swap
    simpa only [mul_assoc] using u
  exact (Near.of_read k.mass a t).symm

#print axioms dag_mul
#print axioms Read.mass
#print axioms blank_near
#print axioms support_right

end YMCS.Marked.Quantize
