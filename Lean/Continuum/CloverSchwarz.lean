import CloverContinuum
import Mathlib.Algebra.QuadraticDiscriminant
/-! Reflection bounds with no division by a potentially vanishing norm. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Half Reversal Bridge.Plane
open scoped ComplexConjugate ComplexOrder
namespace LinkRP
variable {r : ℕ}

variable {ι : Type} [Fintype ι]

def formPositive (A : ι → ι → ℂ) : Prop :=
  ∀ c : ι → ℂ, 0 ≤ ∑ i, ∑ j, c i * conj (c j) * A i j

variable {A : ι → ι → ℂ}

lemma diag_pos (h : formPositive A) (i : ι) : 0 ≤ A i i := by
  classical
  simpa [ite_mul,mul_ite] using h (fun k => if k = i then 1 else 0)

lemma binary_form (h : formPositive A) (i j : ι) (z : ℂ) :
    0 ≤ A i i + conj z * A i j + z * A j i + z * conj z * A j j := by
  classical
  have v := h (fun k => (if k = i then 1 else 0) + (if k = j then z else 0))
  have sc (x y : ι) (t : ℂ) : conj (if x = y then t else 0) = if x = y then conj t else 0 := by
    split <;> simp
  simp [sc,add_mul,mul_add,ite_mul,mul_ite,sum_add_distrib] at v
  refine v.trans_eq ?_
  ring

lemma adjoint_entry (h : formPositive A) (i j : ι) : A j i = conj (A i j) := by
  have a := (Complex.nonneg_iff.mp (diag_pos h i)).2
  have u := (Complex.nonneg_iff.mp (binary_form h i j 1)).2
  have v := (Complex.nonneg_iff.mp (binary_form h i j Complex.I)).2
  simp [← a,Complex.mul_im] at u v
  have w := (Complex.nonneg_iff.mp (diag_pos h j)).2
  apply Complex.ext <;> simp <;> linarith

theorem schwarz (h : formPositive A) (i j : ι) :
    ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
  have hi := (Complex.nonneg_iff.mp (diag_pos h i)).1
  have hj := (Complex.nonneg_iff.mp (diag_pos h j)).1
  let D := Complex.normSq (A i j)
  rw [← Complex.normSq_eq_norm_sq]
  have hd : 0 ≤ D := Complex.normSq_nonneg _
  rcases hd.eq_or_lt with e|e
  · exact e.symm.trans_le (mul_nonneg hi hj)
  have q (x : ℝ) : 0 ≤ (D * (A j j).re) * (x * x) + (2*D)*x + (A i i).re := by
    have v := binary_form h i j ((x:ℂ) * A i j)
    rw [adjoint_entry h i j,map_mul,Complex.conj_ofReal] at v
    have w : (↑D : ℂ) = A i j * conj (A i j) := (Complex.mul_conj _).symm
    have t : 0 ≤ (↑D:ℂ) * A j j * ((x:ℂ) * x) + 2*D*x + A i i := by
      rw [w]
      exact v.trans_eq (by ring)
    simpa [Complex.mul_re,Complex.mul_im] using (Complex.nonneg_iff.mp t).1
  have b := discrim_le_zero q
  unfold discrim at b
  apply le_of_mul_le_mul_left _ e
  change D * D ≤ _
  linarith

end LinkRP

end YMCS.Marked
end
