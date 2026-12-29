import PulseMixture
import ScreenDrift
/-!
# Count transfer steps and inserted contractions separately
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


inductive Run (P : Mat I → Prop) : ℕ → ℕ → Mat I → Prop where
  | empty : Run P 0 0 1
  | step {A X : Mat I} {n s : ℕ} (a : P A) (x : Run P n s X) : Run P (n+1) s (A*X)
  | mark {V X : Mat I} {n s : ℕ} (a : ‖V‖ ≤ 1) (x : Run P n s X) : Run P n (s+1) (V*X)

variable {P : Mat I → Prop} {s t : ℕ}
lemma Run.single (a : P A) : Run P 1 0 A := by simpa using Run.step a Run.empty

lemma Run.unit (p : ‖V‖ ≤ 1) : Run P 0 1 V := by simpa using Run.mark (P:=P) p Run.empty

lemma Run.join (a : Run P n s A) (b : Run P m t B) : Run P (n+m) (s+t) (A*B) := by
  induction a with
  | empty => simpa
  | step p _ ih =>
    rw [Matrix.mul_assoc,Nat.succ_add]
    exact .step p ih
  | mark p _ ih =>
    rw [Matrix.mul_assoc,Nat.succ_add]
    exact .mark p ih

lemma Run.adj (r : ∀ X, P X → P Xᴴ) (a : Run P n s A) : Run P n s Aᴴ := by
  induction a with
  | empty => rw [conjTranspose_one]; exact .empty
  | step p _ ih =>
    rw [conjTranspose_mul]
    exact ih.join (.single (r _ p))
  | mark p _ ih =>
    rw [conjTranspose_mul]
    exact ih.join (.unit (by rwa [l2_opNorm_conjTranspose]))

lemma Run.bound {L : ℝ} (y : 0 ≤ L) (d : ∀ X, P X → ‖X‖ ≤ L)
    (a : Run P n s A) : ‖A‖ ≤ L^n * ‖(1:Mat I)‖ := by
  induction a with
  | empty => simp
  | step p _ ih =>
    rw [pow_succ',mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul (d _ p) ih (norm_nonneg _) y)
  | mark p _ ih =>
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) p).trans ih)

#print axioms Run.join
#print axioms Run.adj
#print axioms Run.bound

end Interlace
end YMCS.Torus.WilsonLoop.Time
