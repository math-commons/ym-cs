import QuantizeRank

/-!
# Calculus of vanishing Frobenius differences with varying matrix sizes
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

def Limited (A : Chain ι) := ∃ c : ℝ, ∀ᶠ n in atTop, ‖A n‖ ≤ c

lemma Mass.limited (h : Mass A x) : Limited A :=
  ⟨_,h.length.eventually (ge_mem_nhds (lt_add_one _))⟩

lemma Limited.mul (h : Limited A) (v : Limited B) : Limited (A*B) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,v⟩ := v
  refine ⟨a*b,?_⟩
  filter_upwards [h,v] with i c d
  exact (norm_mul_le _ _).trans (mul_le_mul c d (norm_nonneg _) ((norm_nonneg _).trans c))

lemma Near.refl (A : Chain ι) : Near A A := by simp [Near]

lemma Near.symm (h : Near A B) : Near B A := by
  simpa only [Near,norm_sub_rev (B _) (A _)] using h

lemma Near.trans (h : Near A B) (v : Near B C) : Near A C := by
  have t := Filter.Tendsto.add h v
  rw [add_zero] at t
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa only [dist_eq_norm] using dist_triangle (A n) (B n) (C n)) t

lemma Near.mass (h : Near A B) (v : Mass A x) : Mass B x := by
  have t : Tendsto (fun n => ‖B n‖-‖A n‖) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _) h.symm
  have q := ((t.add v.length).pow 2)
  simp only [sub_add_cancel,zero_add] at q
  have k : 0 ≤ x := ge_of_tendsto v (.of_forall fun n => sq_nonneg _)
  rwa [Real.sq_sqrt k] at q

lemma Near.limited (h : Near A B) (a : Limited A) : Limited B := by
  obtain ⟨c,t⟩ := a
  refine ⟨1+c,?_⟩
  filter_upwards [t,Filter.Tendsto.eventually h.symm (ge_mem_nhds zero_lt_one)] with n x y
  exact (norm_le_norm_sub_add (B n) (A n)).trans (add_le_add y x)

lemma Near.right (h : Near A B) (v : Limited C) : Near (A*C) (B*C) := by
  obtain ⟨c,t⟩ := v
  have a := Filter.Tendsto.mul_const c h
  rw [zero_mul] at a
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ a
  filter_upwards [t] with n b
  rw [Pi.mul_apply,Pi.mul_apply,← sub_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

lemma Near.left (h : Near A B) (v : Limited C) : Near (C*A) (C*B) := by
  obtain ⟨c,t⟩ := v
  have a := Filter.Tendsto.const_mul c h
  rw [mul_zero] at a
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ a
  filter_upwards [t] with n b
  rw [Pi.mul_apply,Pi.mul_apply,← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

#print axioms Mass.limited
#print axioms Limited.mul
#print axioms Near.refl
#print axioms Near.symm
#print axioms Near.trans
#print axioms Near.mass
#print axioms Near.limited
#print axioms Near.right
#print axioms Near.left

end YMCS.Marked.Quantize
