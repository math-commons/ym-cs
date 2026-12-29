import LoopSlice
import ProbeBound
/-!
# Equal-time operators, including a fundamental winding insertion, on the wall Hilbert space
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge Plane
namespace Spatial
variable (C D : Spatial N)

def winding (N : Shape) (i : Fin 2) : Spatial N where
  toContour := wind 0 i.castSucc
  at_zero := rfl
  flat := by
    intro a ha
    have j : a = (i.castSucc,false) := (List.mem_replicate.mp ha).2
    rw [j]
    fin_cases i <;> decide

def box (x : Base N) (a b : ℕ) : Spatial N where
  toContour := rectangle (Plane.join x 0) 0 1 a b
  at_zero := rfl
  flat := by
    intro i hi
    simp only [rectangle,forward,List.mem_append,List.mem_replicate] at hi
    rcases hi with (((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;> decide

def reframe (g : Plane.Line N) (X : Plane.Links N) : Plane.Links N :=
  fun e => g e.1 * X e * (g (δ e.2 e.1))⁻¹

lemma fill_reframe (g : Plane.Line N) (X : Plane.Links N) :
    fill (reframe g X) = rotate (fun x => g (x 0,x 1)) (fill X) := by
  funext ⟨x,i⟩
  fin_cases i <;> simp [fill,reframe,rotate,Torus.step,δ] <;> rfl

theorem invariant (g : Plane.Line N) (X : Plane.Links N) :
    C.eval (reframe g X) = C.eval X := by
  rw [eval,fill_reframe,Contour.gauge]
  rfl

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def operator : Lp E 2 (sides N) →L[ℂ] Lp E 2 (sides N) :=
  C.multiplier.operator E (sides N)

theorem action (f : Lp E 2 (sides N)) :
    ∀ᵐ X ∂sides N, C.operator E f X = C.eval X • f X :=
  C.multiplier.apply_ae E _ f

theorem norm_le : ‖C.operator E‖ ≤ 1 := C.multiplier.norm_le E _

theorem selfadjoint [CompleteSpace E] : IsSelfAdjoint (C.operator E) :=
  C.multiplier.selfadjoint E _

theorem commutes : Commute (C.operator E) (D.operator E) :=
  C.multiplier.commute E D.multiplier _

end Spatial

#print axioms Spatial.fill_reframe
#print axioms Spatial.invariant
#print axioms Spatial.action
#print axioms Spatial.norm_le
#print axioms Spatial.selfadjoint
#print axioms Spatial.commutes

end YMCS.Torus.WilsonLoop
