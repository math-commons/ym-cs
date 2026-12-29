import QuantizeNear

/-!
# Trace comparisons with one bounded Frobenius factor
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

def Read (A : Chain ι) (x : ℝ) := Tendsto (fun n => (A n).trace.re) atTop (𝓝 x)
def dag (A : Chain ι) : Chain ι := fun n => (A n)ᴴ

lemma trace_control (X Y : Mat I) : |(X*Y).trace.re| ≤ ‖X‖*‖Y‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  have a := gram_bound Y Xᴴ
  rw [← hs,← hs,frobenius_norm_conjTranspose,LengthChange.gram,conjTranspose_conjTranspose] at a
  exact le_of_sq_le_sq (by rw [mul_pow,mul_comm (‖X‖^2)];exact a) (by positivity)

lemma Read.swap (h : Read (A*B) x) : Read (B*A) x := by
  simpa only [Read,Pi.mul_apply,trace_mul_comm (B _) (A _)] using h

lemma Read.first (h : Read (A*B) x) (v : Near A C) (w : Limited B) : Read (C*B) x := by
  obtain ⟨c,t⟩ := w
  have j := Filter.Tendsto.mul_const c v.symm
  rw [zero_mul] at j
  have q : Read ((C-A)*B) 0 := by
    apply squeeze_zero_norm' _ j
    filter_upwards [t] with n b
    rw [Real.norm_eq_abs,Pi.mul_apply,Pi.sub_apply]
    exact (trace_control _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  have s := Filter.Tendsto.add q h
  simpa only [Read,Pi.mul_apply,Pi.sub_apply,Matrix.sub_mul,trace_sub,Complex.sub_re,
    sub_add_cancel,zero_add] using s

lemma Read.second (h : Read (A*B) x) (v : Near B C) (w : Limited A) : Read (A*C) x :=
  (h.swap.first v w).swap

lemma Mass.read (h : Mass A x) : Read (dag A*A) x := by
  simpa only [Mass,hs,LengthChange.gram,Read,dag,Pi.mul_apply] using h

lemma Mass.dag (h : Mass A x) : Mass (Quantize.dag A) x := by
  simpa only [Mass,Quantize.dag,frobenius_norm_conjTranspose] using h

lemma Near.of_read (a : Mass A x) (b : Mass B x) (h : Read (dag B*A) x) : Near A B := by
  have j := (Filter.Tendsto.add a b).sub (Filter.Tendsto.const_mul 2 h)
  rw [show x+x-2*x=0 by ring] at j
  have q : Mass (A-B) 0 := by
    simpa only [Mass,hs_sub,Pi.sub_apply,LengthChange.gram,dag,Pi.mul_apply] using j
  simpa only [Near,Pi.sub_apply,Real.sqrt_zero] using q.length

#print axioms trace_control
#print axioms Read.swap
#print axioms Read.first
#print axioms Read.second
#print axioms Mass.read
#print axioms Mass.dag
#print axioms Near.of_read

end YMCS.Marked.Quantize
