import SignedFiveForward
/-! Represent walking endpoints by nonnegative patch coordinates, including across the seam. -/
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
def anchor (R : ℕ) (x : Site N) : Site N := (fun d => (R : ZMod (N d).val)) - x

def RoomAt (z : Site N) (R m : ℕ) (x : Site N) :=
  ∀ d, ∃ a : ℕ, m ≤ a ∧ a+m ≤ 2*R ∧ x d + z d = (a:ZMod (N d).val)

lemma central (R : ℕ) (x : Site N) : RoomAt (anchor R x) R R x := by
  intro d
  refine ⟨R,le_rfl,by omega,?_⟩
  simp [anchor]

lemma RoomAt.weaken (h : RoomAt z R m x) (a : r ≤ m) : RoomAt z R r x := by
  intro d
  obtain ⟨j,u,v,w⟩ := h d
  exact ⟨j,by omega,by omega,w⟩

lemma RoomAt.move (h : RoomAt z R (m+1) x) (U : Field N) (a : Dir) :
    RoomAt z R m (x + (links U).shift a) := by
  intro d
  obtain ⟨j,b,c,e⟩ := h d
  by_cases u : d = a.1
  · subst d
    by_cases p : a.2 = true
    · refine ⟨j-1,by omega,by omega,?_⟩
      simp only [Pi.add_apply,links,p,if_true,Pi.neg_apply,Pi.single_eq_same,
        Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one,← e]
      abel
    refine ⟨j+1,by omega,by omega,?_⟩
    simp only [Pi.add_apply,links,if_neg p,Pi.single_eq_same,Nat.cast_add,Nat.cast_one,← e]
    abel
  refine ⟨j,by omega,by omega,?_⟩
  by_cases q : a.2 = true <;> simp [links,q,Pi.single_eq_of_ne u,e]

lemma RoomAt.arrive (h : RoomAt z R r x) (U : Field N)
    (w : List Dir) (a : w.length+m ≤ r) : RoomAt z R m ((links U).endAt x w) := by
  induction w generalizing r x with
  | nil =>
    simpa [Links.endAt] using h.weaken (show m ≤ r by omega)
  | cons d w ih =>
    rw [Links.start]
    rw [List.length_cons] at a
    exact ih ((h.weaken (by omega : w.length+m+1 ≤ r)).move U d) le_rfl

end YMCS.Marked.Shell.LocalPhase
end
