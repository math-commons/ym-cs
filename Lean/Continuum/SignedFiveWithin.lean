import SignedFiveFrozen
/-! Support balls measured in link steps. -/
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

def WalkBall (x : Site N) (r : ℕ) (y : Site N) :=
  ∃ p : List Dir, p.length ≤ r ∧ (links (1:Field N)).endAt x p = y

lemma here (x : Site N) (r : ℕ) : WalkBall x r x :=
  ⟨[],Nat.zero_le _,by simp [Links.endAt]⟩

lemma WalkBall.grow (h : WalkBall x r y) (a : r ≤ d) : WalkBall x d y :=
  let ⟨p,b,c⟩ := h
  ⟨p,b.trans a,c⟩

lemma WalkBall.join (h : WalkBall x r y) (a : WalkBall y d z) : WalkBall x (r+d) z := by
  obtain ⟨p,b,rfl⟩ := h
  obtain ⟨q,c,rfl⟩ := a
  exact ⟨p ++ q,by rw [List.length_append]; omega, by simp [Links.endAt,add_assoc]⟩

lemma WalkBall.next (h : WalkBall x r y) (a : Dir) :
    WalkBall x (r+1) (y + (links (1:Field N)).shift a) := by
  exact h.join ⟨[a],le_rfl,by simp [Links.endAt]⟩

lemma WalkBall.flip (h : WalkBall x r y) : WalkBall y r x := by
  obtain ⟨p,b,rfl⟩ := h
  exact ⟨(links (1:Field N)).backward p,by simpa [Links.backward] using b,
    ((links (1:Field N)).reverse_along x p).2⟩

lemma WalkBall.cover (h : WalkBall x r y) : RoomAt (anchor r x) r 0 y := by
  obtain ⟨p,b,rfl⟩ := h
  exact (central _ _).arrive 1 _ (by omega)

lemma WalkBall.calm (h : WalkBall x r y) (a : Calm U x (r+d) t) : Calm U y d t := by
  obtain ⟨p,b,rfl⟩ := h
  exact a.walk p (by omega)

end YMCS.Marked.Shell.LocalPhase
end
