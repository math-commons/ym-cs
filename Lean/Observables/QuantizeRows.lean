import QuantizedFull

/-!
# Changing rows in all three Gram tables simultaneously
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

open CrossTrace (Grid Tests Probe approx raw prob Tracks duo earlyPart latePart)


variable {o : Fin m} {P Q : Grid m} {D : Table m}
variable {α : Type} {L : Filter α} {P' Q' : α → Grid m} {D' : α → Table m}

open InfiniteBox.FourStrip (contract contract_limit)
variable {t₀ : Fin n} {U : Fin n → Fin m → ℂ}

def pull {α β : Type} [Fintype α] (U : β → α → ℂ) (P : α → α → ℂ) :=
  fun i j => contract (U i) (U j) P

def two (U : Fin n → Fin m → ℂ) (i : Pairs n) (j : Pairs m) := U i.1 j.1 * U i.2 j.2

def keep (U : Fin n → Fin m → ℂ) (t : Fin n) (o : Fin m) :=
  ∀ i, U t i = if i = o then 1 else 0

lemma gram_row {α : Type} [Fintype α] (A : α → Mat I) (x y : α → ℂ) :
    LengthChange.gram (∑ i, x i • A i) (∑ j, y j • A j) =
      contract x y (fun i j => LengthChange.gram (A i) (A j)) := by
  rw [gram_add]
  simp only [contract,LengthChange.gram,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Matrix.sum_mul,trace_sum,smul_mul_assoc,trace_smul,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma product_row (A B : Fin m → Mat I) (U : Fin n → Fin m → ℂ) (i : Pairs n) :
    (∑ j, U i.1 j • A j) * (∑ k, U i.2 k • B k) =
    ∑ j, two U i j • (A j.1 * B j.2) := by
  rw [Fintype.sum_prod_type,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rfl

lemma pull_rate {α β : Type} [Fintype α] (U : β → α → ℂ) (P : α → α → ℂ) (x : ℝ) :
    pull U (rate x P) = rate x (pull U P) := by
  funext i j
  simp only [pull,contract,rate,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms gram_row
#print axioms product_row
#print axioms pull_rate

end YMCS.Marked.Quantize
