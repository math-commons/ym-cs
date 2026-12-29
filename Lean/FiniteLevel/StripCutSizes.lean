import StripApproach
/-!
# Even rounded lengths and exact recovery of the original shape
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}
open Torus.ObservationGrid
variable {ι : Type} {lmt : Filter ι} {W M : ι → Shape} {b₀ : ι → ℝ} {L H K : Period}
variable {a₀ a₁ u v : ι → ℕ} {x : ℝ}

def depth (β x : ℝ) := ⌊β*x/8⌋₊ + 1

def remainder (N : Shape) (β x : ℝ) := (N 2).val - (depth β x + 2)

abbrev resize (N : Shape) (r s : ℕ) := rect (N 0).val (N 1).val r s

lemma lengths (β x : ℝ) : depth β x + 1 + depth β x + 1 = (Physical.count β x).val := by
  change depth β x + 1 + depth β x + 1 = endIndex ⌊β*x/8⌋₊ + 1
  unfold depth endIndex
  omega

lemma transverse (N : Shape) (r s : ℕ) {i : Axis} (p : i ≠ 2) :
    resize N r s i = N i := by
  apply Subtype.ext
  fin_cases i
  · exact max_eq_right (show 1 ≤ (N 0).val from (N 0).property)
  · exact max_eq_right (show 1 ≤ (N 1).val from (N 1).property)
  exact (p rfl).elim

lemma clipped (d : EvenBox N) (p : 1 ≤ r) : EvenBox (resize N r r) := by
  intro i
  by_cases h : i = 2
  · subst i
    refine ⟨r-1,?_⟩
    rw [LengthChange.count,endIndex]
    omega
  rw [transverse _ _ _ h]
  exact d i

lemma restores (u : (Physical.count β x).val < (N 2).val) :
    resize N (depth β x) (remainder N β x) = N := by
  funext i
  by_cases h : i = 2
  · subst i
    apply Subtype.ext
    change (resize N (depth β x) (remainder N β x) 2).val = (N 2).val
    rw [LengthChange.count]
    rw [← lengths] at u
    unfold remainder
    omega
  exact transverse N _ _ h

lemma rest_size (u : (Physical.count β x).val < (N 2).val) :
    1 ≤ remainder N β x ∧
    (resize N (remainder N β x) (remainder N β x) 2).val + (Physical.count β x).val =
      2 * (N 2).val := by
  rw [LengthChange.count,← lengths]
  rw [← lengths] at u
  unfold remainder
  omega

#print axioms lengths
#print axioms transverse
#print axioms clipped
#print axioms restores
#print axioms rest_size

end YMCS.Marked.FiniteLevel.Flow.Strips
