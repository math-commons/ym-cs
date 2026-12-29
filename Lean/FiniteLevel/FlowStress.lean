import FlowCancellation
/-!
# The continuum shape derivative is a combination of torus thermal forces
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

def radiusAt (n m : ℕ) := 2 * scale (regularGrid m) n
def block (n m : ℕ) (t : ℝ) :=
  ObservationGrid.cell (t * radiusAt n m) (2 * radiusAt n m) (2 * radiusAt n m)

def force (P : Period → ℝ) (n m : ℕ) (x : ℝ) :=
  2 * Stress.radial P (block n m (aspect n)) x -
    Stress.radial P (block n m (2*aspect n)) x

lemma regularity (p : Candidate 1 k P) : Stress.Regular P := by
  have q := Five.actual_trace one_pos p one_pos 0
  have w : Five.box (slide P 0) 1 = Stress.rect P := by
    funext t x y
    simp [Five.box,slide,Stress.rect]
  rw [w] at q
  obtain ⟨_,_,_,_,e⟩ := p
  exact ⟨e.1,q⟩

lemma live (n m : ℕ) (v : 0 < y) : block n m y ∈ sizes := by
  have a : 0 < radiusAt n m := mul_pos two_pos (scale_pos _ _)
  intro i
  fin_cases i <;> simp [block,ObservationGrid.cell] <;> positivity

lemma scaling (P : Period → ℝ) (n m : ℕ) (x t : ℝ) :
    Five.box P (2/x*scale (regularGrid m) n) t 2 2 = Stress.ray P (block n m t) x := by
  apply congrArg P
  funext i
  fin_cases i <;> simp [block,ObservationGrid.cell,radiusAt] <;> ring

theorem physical_derivative (p : Candidate 1 k P) (n m : ℕ) (h : 0 < x) :
    HasDerivAt (shapeValue P n m) (force P n m x) x := by
  have q := regularity p
  have u := q.ray_at (live n m (aspect_pos n)) h
  have v := q.ray_at (live n m (mul_pos two_pos (aspect_pos n))) h
  refine ((u.const_mul 2).sub v).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp only [shapeValue,Thin.reading,Thin.countAt,Real.log_exp,scaling,Pi.sub_apply]

#print axioms regularity
#print axioms live
#print axioms scaling
#print axioms physical_derivative

end YMCS.Marked.FiniteLevel.Flow
