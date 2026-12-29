import CylinderVacuum

/-!
# Unconditional joint cylinder construction with a common time evolution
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

structure Theory (l : ℕ) (F : CommonTime.Flow E) (φ : Word S → E) : Prop where
  products : Realizes l φ
  shifts : Acts φ F.T
  continuous : ∀ x, Continuous (fun t => F.T t x)
  vacuum_state : ‖φ (vacuum S)‖ = 1 ∧ CommonTime.invariant F (φ (vacuum S))
  generates : CommonTime.generates F φ
  criterion : ∀ μ : ℝ, 0 < μ → (CommonTime.Gap F μ ↔ Decay S l μ)
  active : CommonTime.Active F ↔ Survives S l

def Constructed (S : Base) (l : ℕ) :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V),
    CompleteSpace V ∧ ∃ (F : CommonTime.Flow V) (φ : Word S → V), Theory l F φ

theorem construct (S : Base) (l : ℕ) : Constructed S l := by
  obtain ⟨V,n,i,c,f,h⟩ := hilbert S l
  obtain ⟨T,t⟩ := maps h
  let F := flow t h
  have y : Acts f F.T := t
  exact ⟨V,n,i,c,F,f,h,y,strong F h y,unit_vector F h y,
    generates F h,fun _ p => gap_iff F h y p,excitation F h y⟩

#print axioms construct

end YMCS.Marked.InfiniteBox.Cylinder
