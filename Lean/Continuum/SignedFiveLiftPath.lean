import SignedFiveWithin
/-! Lifting a coarse walk to the starts of its fine blocks. -/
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
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

lemma lift_step_forward (o : ℕ+) (x : Site M) (i : Axis) :
    WalkBall (Cells.start o x) o.val (Cells.start o (Torus.step x i)) :=
  ⟨segment i o.val,by simp [YMCS.TreeQuotient.segment],segment_end _ _ _⟩

lemma lift_step_dir (o : ℕ+) (x : Site M) (a : Dir) :
    WalkBall (Cells.start o x) o.val (Cells.start o (x + (links (1:Field M)).shift a)) := by
  rcases a with ⟨i,b⟩
  cases b
  · exact lift_step_forward o x i
  let z := x + (links (1:Field M)).shift (i,true)
  have e : Torus.step z i = x := by
    change x + -Pi.single i (1:ZMod (M i).val) + Pi.single i 1 = x
    abel
  have h := (lift_step_forward o z i).flip
  rw [e] at h
  exact h

lemma WalkBall.lift {x y : Site M} (h : WalkBall x r y) (o : ℕ+) :
    WalkBall (Cells.start o x) (r*o.val) (Cells.start o y) := by
  obtain ⟨p,b,rfl⟩ := h
  suffices WalkBall (Cells.start o x) (p.length*o.val)
      (Cells.start o ((links (1:Field M)).endAt x p)) from this.grow (Nat.mul_le_mul_right _ b)
  clear b
  induction p generalizing x with
  | nil => simpa [Links.endAt] using here (Cells.start o x) 0
  | cons a p ih =>
    rw [Links.start,List.length_cons,Nat.add_mul,one_mul,add_comm]
    exact (lift_step_dir o x a).join ih

def Alike (x : Site N) (r : ℕ) (U V : Field N) :=
  ∀ y, WalkBall x r y → ∀ i, U (y,i) = V (y,i)

lemma around (x : Site N) (h : Agree (2*r+1) U V) :
    Alike x r (slide (anchor r x) U) (slide (anchor r x) V) :=
  fun _ a i => h _ i a.cover.inside

end YMCS.Marked.Shell.LocalPhase
end
