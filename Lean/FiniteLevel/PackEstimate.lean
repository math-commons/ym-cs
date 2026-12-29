import PackColumns
/-!
# Cauchy bound for an arbitrary family of strips padded at both ends
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Packing
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange Padding
open scoped Matrix.Norms.Frobenius
variable {N : Shape} {a b j r s l n m t u v : ℕ} {β : ℝ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

def totalDiag (V : S → S → ℂ) := ∑ i, (V i i).re

def crossCost (V W : S → S → ℂ) :=
  ∑ i, ∑ j, (V j i * W i j).re

def table (A : S → Mat I) (i j : S) := LengthChange.gram (A i) (A j)

lemma diagonal (B A : S → Mat I) (L : Mat (I × I))
    (h : L * cols A = cols B) :
    (LengthChange.gram L (cols B * (cols A)ᴴ)).re = totalDiag (table B) := by
  rw [LengthChange.gram,conjTranspose_mul,conjTranspose_conjTranspose,trace_mul_cycle,
    h,trace_mul_comm]
  simp only [totalDiag,trace,diag_apply,Complex.re_sum,pairing,table]

lemma crossed (B A : S → Mat I) :
    (LengthChange.gram (cols B * (cols A)ᴴ) (cols B * (cols A)ᴴ)).re =
      crossCost (table A) (table B) := by
  rw [LengthChange.gram,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    trace_mul_cycle,← Matrix.mul_assoc,Matrix.mul_assoc]
  unfold crossCost
  rw [trace]
  simp only [diag_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Complex.re_sum]
  simp only [pairing, table]

theorem pack (D E : Mat I) (A : S → Mat I) :
    let B := fun i => D * A i * E
    totalDiag (table B) ^ 2 ≤
      ((LengthChange.gram D D).re * (LengthChange.gram E E).re) *
        crossCost (table A) (table B) := by
  intro B
  let L := bothEnds D E
  let C := cols B * (cols A)ᴴ
  have a := gram_bound L C
  have b : (LengthChange.gram L L).re =
      (LengthChange.gram D D).re * (LengthChange.gram E E).re := by
    rw [show L = bothEnds D E from rfl,price,gram_real D,gram_real E]
    simp
  have q := (sq_le_sq.mpr (show |(LengthChange.gram L C).re| ≤ |‖LengthChange.gram L C‖| by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact Complex.abs_re_le_norm _))
  unfold C at a
  rw [b,crossed] at a
  rw [← diagonal B A L (action D E A)]
  exact q.trans a

#print axioms diagonal
#print axioms crossed
#print axioms pack
end YMCS.Marked.FiniteLevel.Packing
