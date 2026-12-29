import BoxGapTest

/-!
# The empty word is an invariant unit vector
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}
variable {ι : Type} [Fintype ι] {s : ι → ℕ}
open scoped InnerProductSpace
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped NNReal
variable {φ : StateWord → E}
variable {T : ℝ≥0 → E →L[ℂ] E}
variable (A : CommonTime.Flow E)
open CommonTime (Gap Active delta sharp energy)

def empty : StateWord :=
  ⟨0,⟨Fin.elim0,Fin.elim0⟩,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

lemma move_empty (s : ℝ≥0) : advance empty s = empty := by
  have q : move empty.data s = empty.data := by
    change Plan.mk empty.data.labels _ = Plan.mk empty.data.labels _
    congr 1
    exact funext fun j => Fin.elim0 j
  unfold advance
  have y : ∀ v : Upper (move empty.data s), StateWord.mk empty.count (move empty.data s) v =
      empty := by rw [q];intro;rfl
  exact y _

lemma empty_mean (l : ℕ) (P : Plan 0) (h : Clear P L) : physical l P L = 1 := by
  haveI := BoxControl.fine_live
  obtain ⟨G,t,q,r⟩ := shapes h.1
  have a := placed_limit l h t q r (round_tracks P)
  refine tendsto_nhds_unique a (tendsto_const_nhds.congr fun w => ?_)
  unfold placed Torus.moment
  simp [normalized (held w)]

lemma empty_inner (z : Scalar l r) : kernel l empty empty = 1 := by
  let P : Plan 0 := pair empty.data empty.data
  have i : Function.Injective P.pos := fun j => Fin.elim0 j
  have h : plane l P = 1 := tendsto_nhds_unique ((cube_limit z i).congr'
    ((large_clear i).mono fun n e => empty_mean l P e)) tendsto_const_nhds
  have y : sign empty.data = 1 := by simp [sign,empty]
  change sign empty.data * plane l P = _
  rw [y,h,one_mul]

lemma unit_vector (h : Realizes l φ) (t : Acts φ A.T) (z : Scalar l r) :
    ‖φ empty‖ = 1 ∧ CommonTime.invariant A (φ empty) := by
  refine ⟨?_,fun s => by rw [t.2,move_empty]⟩
  have i := h.inner empty empty
  rw [empty_inner z] at i
  have j := inner_self_eq_norm_sq (𝕜:=ℂ) (φ empty)
  rw [i] at j
  change 1 = ‖φ empty‖^2 at j
  nlinarith [norm_nonneg (φ empty)]

#print axioms move_empty
#print axioms empty_mean
#print axioms empty_inner
#print axioms unit_vector

end YMCS.Marked.InfiniteBox
