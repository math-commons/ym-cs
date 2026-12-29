import CylinderGap

/-!
# Joint reflection estimate for all exterior lengths on one cut
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {ι : Type} [Fintype ι]

lemma gram_ext (A : Mat I) (B : ι → Mat I) (x : ι → ℂ) :
    ‖∑ i, x i * LengthChange.gram A (B i)‖^2 ≤
    (LengthChange.gram A A).re *
      (∑ i, ∑ k, conj (x i)*x k * LengthChange.gram (B i) (B k)).re := by
  have t := gram_bound A (∑ i, conj (x i) • B i)
  rw [gram_full] at t
  have e : LengthChange.gram A (∑ i, conj (x i) • B i) =
      ∑ i, x i * LengthChange.gram A (B i) := by
    simp only [LengthChange.gram,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
      starRingEnd_self_apply,Matrix.sum_mul,trace_sum,smul_mul_assoc,trace_smul,smul_eq_mul]
  simpa only [e,starRingEnd_self_apply] using t

set_option maxHeartbeats 1000000 in
theorem polynomial_exterior (v : 0 ≤ β) (j l a b r : ℕ) (s : ι → ℕ)
    (f : S → Mask (Port a b r)) (z : S → ℂ) (x : ι → ℂ) :
    ‖∑ i, x i * LengthChange.entry (LengthChange.count a b r (s i)) β j l (mixture f z)‖^2 ≤
    (normEntry (LengthChange.count a b r r) β j l (mixture f z)).re *
      (∑ i, ∑ k, conj (x i)*x k * total (rect a b (s i) (s k)) β j l).re := by
  let D := dim 1 a b
  obtain ⟨J,f₀,d,k₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) v j h)
  have e (q) : LengthChange.gram (testMatrix T f z) (emptyMatrix T q) =
      LengthChange.entry (LengthChange.count a b r q) β j l (mixture f z) :=
    entry_eq (N:=rect a b r q) (F:=F) (j:=j) (LengthChange.count a b r q) (p:=v) (h:=h) T f z
  have w (q u) : LengthChange.gram (emptyMatrix T q) (emptyMatrix T u) =
      total (rect a b q u) β j l :=
    total_eq (N:=rect a b q u) (F:=F) (j:=j) (LengthChange.count a b q u) (p:=v) (h:=h) T
  have y := gram_ext (testMatrix T f z) (fun i => emptyMatrix T (s i)) x
  simp only [e,w] at y
  erw [← norm_eq (N:=rect a b r r) (F:=F) (j:=j) (LengthChange.count a b r r) (p:=v) (h:=h) T f z]
  exact y

#print axioms gram_ext
#print axioms polynomial_exterior

end YMCS.Marked.InfiniteBox.Cylinder
