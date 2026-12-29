import SignedFiveBuffer
/-! Total patch energy controls every oriented face reached from the anchor. -/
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

open Torus.Cells Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}

variable {z x : Site N}

lemma RoomAt.slot (h : RoomAt z R m x) : ∃ u : Slots (2*R+1), addr z x = atSlot N u := by
  choose a b c e using h
  refine ⟨fun d => ⟨a d,by have := c d; omega⟩,funext (fun d => e d)⟩

lemma RoomAt.inside (h : RoomAt z R m x) (d : Axis) : (addr z x d).val < 2*R+1 := by
  obtain ⟨j,_,a,b⟩ := h d
  change (x d + z d).val < _
  rw [b,ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans_lt (by omega)

lemma all_orientations (U : Field N) (x : Site N) (p : 0 ≤ v)
    (a : ∀ d : Axis, Vacuum.defect (face U x (d+1) (d+2)) ≤ v) (i j : Axis) :
    Vacuum.defect (face U x i j) ≤ v := by
  have o : ∀ i j : Axis, i = j ∨ ∃ k : Axis,
      (i = k+1 ∧ j = k+2) ∨ (j = k+1 ∧ i = k+2) := by decide
  rcases o i j with rfl|⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rw [Forest.diagonal]; exact p
  · exact a k
  rw [Forest.exchanged]
  exact a k

lemma nearby_faces (U : Field N) (x : Site N) (p : 0 ≤ v) (h : cost (2*R+1) U ≤ v) :
    Calm (slide (anchor R x) U) x R v := by
  intro w a i j
  let V := slide (anchor R x) U
  obtain ⟨u,b⟩ := ((central R x).arrive (m:=0) V w (by omega)).slot
  rw [face_slide]
  change Vacuum.defect (face U (addr (anchor R x) ((links V).endAt x w)) i j) ≤ v
  rw [b]
  apply all_orientations U _ p _ i j
  intro d
  exact (local_face_le _ U d).trans ((single_le_sum
    (f:=fun j => pointCost U (atSlot N j)) (fun _ _ => point_pos _ _) (mem_univ u)).trans h)

end YMCS.Marked.Shell.LocalPhase
end
