import CylinderEnergy

/-!
# The cylinder state of the empty word is invariant and normalized
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}

def vacuum (S : Base) : Word S :=
  ⟨0,⟨Fin.elim0,Fin.elim0⟩,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

lemma move_vacuum (S : Base) (s : ℝ≥0) : advance (vacuum S) s = vacuum S := by
  have q : move (vacuum S).data s = (vacuum S).data := by
    change Plan.mk (vacuum S).data.labels _ = Plan.mk (vacuum S).data.labels _
    congr 1
    exact funext fun j => Fin.elim0 j
  unfold advance
  have y : ∀ v : Forward S.x S.y (move (vacuum S).data s),
      Word.mk (vacuum S).count (move (vacuum S).data s) v = vacuum S := by rw [q];intro;rfl
  exact y _

lemma vacuum_inner (S : Base) (l : ℕ) : kernel l (vacuum S) (vacuum S) = 1 := by
  let P : Plan 0 := pair (vacuum S).data (vacuum S).data
  have i : Separated S.x S.y P := fun j => Fin.elim0 j
  have h : limit l S.x S.y P = 1 := tendsto_nhds_unique ((tends l S.px S.py i).congr'
    ((i.clear S.px S.py).mono fun _ e => empty_mean l P e)) tendsto_const_nhds
  have y : sign (vacuum S).data = 1 := by simp [sign,vacuum]
  change sign (vacuum S).data * limit l S.x S.y P = _
  rw [y,h,one_mul]

lemma unit_vector (F : CommonTime.Flow E) (h : Realizes l φ) (t : Acts φ F.T) :
    ‖φ (vacuum S)‖ = 1 ∧ CommonTime.invariant F (φ (vacuum S)) := by
  refine ⟨?_,fun s => by rw [t.2,move_vacuum]⟩
  have i := h.inner (vacuum S) (vacuum S)
  rw [vacuum_inner] at i
  have j := inner_self_eq_norm_sq (𝕜:=ℂ) (φ (vacuum S))
  rw [i] at j
  change 1 = ‖φ (vacuum S)‖^2 at j
  nlinarith [norm_nonneg (φ (vacuum S))]

#print axioms move_vacuum
#print axioms vacuum_inner
#print axioms unit_vector

end YMCS.Marked.InfiniteBox.Cylinder
