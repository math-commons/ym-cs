import SignedFiveLegs
import FaceEvents
/-! Pull a bounded outgoing face test back through the true, uncut conditional kernel. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}

def Facial (x : Site M) (f : Comparison.Test M) :=
  ∀ U V : Field M, (∀ i, U (x,i) = V (x,i)) →
    (∀ i j, U (Torus.step x i,j) = V (Torus.step x i,j)) → f.w U = f.w V

def Forces (x : Site M) (t : ℝ) (f : Comparison.Test M) :=
  ∀ V, f.w V ≠ 0 → ∃ i j, t < Vacuum.defect (face V x i j)

lemma face_alarm (x : Site M) (i : Axis) (t : ℝ) :
    Facial x (Forest.badFace t (x,i)) ∧ Forces x t (Forest.badFace t (x,i)) := by
  constructor
  · intro U V a b
    have q (i j : Axis) : face U x i j = face V x i j := by simp only [face,a,b]
    simp only [Forest.badFace,Comparison.Test.restrict,Comparison.Test.sure,Set.indicator,Set.mem_setOf_eq,q]
  intro V e
  refine ⟨i+1,i+2,?_⟩
  by_contra h
  exact e (by simp [Forest.badFace,Comparison.Test.restrict,Set.indicator,h])

def pulled (l : ℕ+) (p : 0 ≤ s) (f : Comparison.Test M) : Comparison.Test (Cells.fine l M) :=
  Comparison.Test.back (Cut.whole l M) p f

lemma shifted_kernel (l : ℕ+) (p : 0 ≤ s) (f : Comparison.Test M) (U : Field (Cells.fine l M)) :
    (pulled l p f).w U =
      ∫ W, std s W / normal s ^ Fintype.card (Site M × Axis) *
        f.w (W * Vacuum.predict l M U) ∂prior M := by
  letI := right_haar
  let y := Vacuum.predict l M U
  have m : MeasurePreserving (fun W => W*y) (prior M) (prior M) := by
    unfold prior
    exact measurePreserving_mul_right _ _
  change (∫ V, Comparison.Test.joint (Cut.whole l M) f s U V ∂prior M) = _
  conv_lhs => rw [← m.map_eq]
  rw [integral_map m.measurable.aemeasurable]
  · simp only [Comparison.Test.joint,Cut.K,Cut.whole,mul_one,kernel,y,mul_inv_cancel_right]
  rw [m.map_eq]
  exact (Comparison.Test.joint_int _ _ p U).aestronglyMeasurable

end YMCS.Marked.Shell.LocalPhase
end
