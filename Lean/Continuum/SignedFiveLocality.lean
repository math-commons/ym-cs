import SignedFiveForwardTest
/-! The pullback is measurable and supported inside the patch of fine prediction links. -/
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

def root (l : ℕ+) (x : Site M) := anchor (reachFace l) (Cells.start l x)

def spanFine (l : ℕ+) := 2*reachFace l+1

lemma next_start (x : Site M) (i : Axis) :
    RoomAt (root l x) (reachFace l) (reach l) (Cells.start l (Torus.step x i)) := by
  let U := (1 : Field (Cells.fine l M))
  rw [← segment_end U]
  exact (central _ _).arrive _ _ (by simp [YMCS.TreeQuotient.segment,reachFace])

def patchPay (l : ℕ+) (p : 0 ≤ s) (x : Site M) (f : Comparison.Test M) (U : Field (Cells.fine l M)) :=
  (pulled l p f).w (slide (root l x) U)

lemma patch_meas (l : ℕ+) (p : 0 ≤ s) (x : Site M) (f : Comparison.Test M) :
    Measurable (patchPay l p x f) := (pulled l p f).meas.comp (slide_law _).measurable

lemma Facial.patch_eq (h : Facial x f) (p : 0 ≤ s) {U V : Field (Cells.fine l M)}
    (e : Agree (spanFine l) U V) : patchPay l p x f U = patchPay l p x f V := by
  have a : RoomAt (root l x) (reachFace l) (reach l) (Cells.start l x) :=
    (central _ _).weaken (Nat.le_add_left _ _)
  rw [patchPay,patchPay,shifted_kernel,shifted_kernel]
  refine integral_congr_ae (Eventually.of_forall fun W => congrArg (_ * ·) (h _ _ ?_ ?_))
  · intro i
    simp only [Pi.mul_apply,a.predict e]
  intro i j
  simp only [Pi.mul_apply,(next_start x i).predict e]

end YMCS.Marked.Shell.LocalPhase
end
