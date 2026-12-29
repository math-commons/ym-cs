import TightGram

/-!
# A three-trace cost for doubling any marked half slab
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding.Tight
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

open Quantize (hs hs_sub empty_hermitian empty_twice)

def cost (u v w : ℝ) := v + 2*Real.sqrt (u*(u*v-w^2))

lemma estimate (A D V : Mat I) (p : Dᴴ = D) (e : V = D*D) :
    (gram D D).re * (gram (D*A) (D*A)).re ≤
      cost (gram D D).re (gram V V).re (gram D V).re * (gram A A).re := by
  by_cases h : D = 0
  · simp [e,h,cost,LengthChange.gram]
  let u := (gram D D).re
  let v := (gram V V).re
  let w := (gram D V).re
  have b : 0 < u := by
    unfold u
    rw [gram_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr h)
  let x := w/u
  let H := ‖V-(x:ℂ) • D‖
  have k : H^2 = v - u*x^2 := by
    have f := deviation D V x
    change H^2 = v-2*x*w+x^2*u at f
    rw [f]
    unfold x
    field_simp
    ring
  have m : u * x^2 ≤ v := sub_nonneg.mp (k ▸ (sq_nonneg H) :
    0 ≤ v - u*x^2)
  have q : Real.sqrt (u*(u*v-w^2)) = u*H := by
    have t : u*(u*v-w^2) = (u*H)^2 := by
      rw [mul_pow,k]
      unfold x
      field_simp
    rw [t,Real.sqrt_sq (mul_nonneg b.le (norm_nonneg _))]
  rw [gram_sq (D*A),gram_sq A]
  have j := compress A D p x
  rw [← e] at j
  apply (mul_le_mul_of_nonneg_left j b.le).trans
  change u*((x^2+2*H)*_) ≤ cost u v w * _
  rw [← mul_assoc,cost,q]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

lemma cost_continuous : Continuous (fun z : ℝ × ℝ × ℝ => cost z.1 z.2.1 z.2.2) := by
  unfold cost
  fun_prop

#print axioms estimate
#print axioms cost_continuous

end YMCS.Marked.Padding.Tight
