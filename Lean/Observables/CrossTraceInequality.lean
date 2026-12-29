import CrossTraceEntries

/-!
# A crossing inequality for arbitrary families of matrices
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.CrossTrace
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

abbrev Grid (m : ℕ) := Fin m → Fin m → ℂ

def matchSum (G H : Grid m) : ℝ := (∑ i, ∑ j, G i j * conj (H i j)).re

def rows (A : Fin m → Mat I) : Grid m := fun i j => gram (A i) (A j)

def array (A B : Fin m → Mat I) (x : Cell I) := ∑ i, tensor (A i) (B i) x

lemma pair_array (A B C D : Fin m → Mat I) (f : Cell I → Cell I) :
    ∑ x, array A B x * conj (array C D (f x)) =
    ∑ i, ∑ j, ∑ x, tensor (A i) (B i) x * conj (tensor (C j) (D j) (f x)) := by
  simp only [array,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

lemma cost (A B : Fin m → Mat I) :
    (∑ x, array A B x * conj (array A B x)).re = matchSum (rows A) (rows B) := by
  rw [pair_array A B A B (fun x => x)]
  simp only [straight,matchSum,rows]

lemma pointwise (a b : ℂ) :
    2*(a*conj b).re ≤ (a*conj a).re + (b*conj b).re := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linarith only [sq_nonneg (a.re-b.re),sq_nonneg (a.im-b.im)]

lemma twist_bound (f g : Cell I → ℂ) :
    2*(∑ x, f x * conj (g (turn x))).re ≤
      (∑ x, f x * conj (f x)).re + (∑ x, g x * conj (g x)).re := by
  rw [← turn_sum (fun x => g x * conj (g x))]
  simp only [Complex.re_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => pointwise _ _

theorem bound (A B C D : Fin m → Mat I) :
    2*(∑ i, ∑ j, gram (A i*D j) (C j*B i)).re ≤
      matchSum (rows A) (rows B) + matchSum (rows C) (rows D) := by
  have h := twist_bound (array A B) (array C D)
  rw [cost,cost,pair_array] at h
  simpa only [crossed] using h

#print axioms pair_array
#print axioms cost
#print axioms pointwise
#print axioms twist_bound
#print axioms bound

end YMCS.Marked.CrossTrace
