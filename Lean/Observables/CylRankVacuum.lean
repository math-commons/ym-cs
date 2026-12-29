import CylRankSpace

/-!
# Vacuum dimension and uniqueness from the top heat multiplicity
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
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W₀ : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}
variable {δ : ℝ} {F₀ : Period → ℝ}
open CommonTime (excited Active Gap)
variable {F : CommonTime.Flow E}


variable [CompleteSpace E]

def UniqueVacuum (F : CommonTime.Flow E) (φ : Word S → E) :=
  ∀ x, CommonTime.invariant F x → ∃ c : ℂ, c • φ (vacuum S) = x

theorem Theory.vacuum_dimension (t : Theory l F φ) (f : Replicas.Profile l F₀)
    (h₀ : HeatList (fun t => Stress.rect F₀ t S.x S.y) W₀) (m : Stress.Edge W₀ d) :
    FiniteDimensional ℂ (fixedSpace F) ∧
      1 ≤ Module.finrank ℂ (fixedSpace F) ∧ Module.finrank ℂ (fixedSpace F) ≤ d^2 := by
  obtain ⟨μ,v,b⟩ := Stress.positive_separation h₀
  obtain ⟨C,_,a⟩ := cool S.px S.py h₀ m b
  obtain ⟨h,k⟩ := t.invariant_bound f a m.1 v
  have u : (⟨φ (vacuum S),(fixed_iff _).mpr t.vacuum_state.2⟩ : fixedSpace F) ≠ 0 := by
    intro y
    have j : φ (vacuum S) = 0 := congrArg Subtype.val y
    simpa [j] using t.vacuum_state.1
  haveI : Nontrivial (fixedSpace F) := ⟨_,_,u⟩
  exact ⟨h,Module.finrank_pos,k⟩

theorem Theory.unique (t : Theory l F φ) (f : Replicas.Profile l F₀)
    (h₀ : HeatList (fun t => Stress.rect F₀ t S.x S.y) W₀) (m : Stress.Edge W₀ 1) : UniqueVacuum F φ := by
  obtain ⟨_,a,b⟩ := t.vacuum_dimension f h₀ m
  have h : Module.finrank ℂ (fixedSpace F) = 1 := le_antisymm (by simpa using b) a
  let w : fixedSpace F := ⟨φ (vacuum S),(fixed_iff _).mpr t.vacuum_state.2⟩
  have y : w ≠ 0 := by
    intro e
    have j : φ (vacuum S) = 0 := congrArg Subtype.val e
    simpa [j] using t.vacuum_state.1
  have g := (finrank_eq_one_iff_of_nonzero w y).mp h
  intro x p
  let v : fixedSpace F := ⟨x,(fixed_iff _).mpr p⟩
  obtain ⟨c,k⟩ := Submodule.mem_span_singleton.mp
    (show v ∈ Submodule.span ℂ {w} by rw [g];trivial)
  exact ⟨c,congrArg Subtype.val k⟩

theorem finite_vacuum (l : ℕ) (S : Base) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V),
      CompleteSpace V ∧ ∃ (B : CommonTime.Flow V) (ψ : Word S → V),
      Theory l B ψ ∧ FiniteDimensional ℂ (fixedSpace B) ∧
      1 ≤ Module.finrank ℂ (fixedSpace B) ∧ (∃ μ, 0 < μ ∧ Gap B μ) ∧
      (Active B ↔ Survives S l) := by
  obtain ⟨Z₀,h,j⟩ := Stress.actual (l:ℤ)
  obtain ⟨W,b⟩ := h.trace.lists S.px S.py
  obtain ⟨d,k⟩ := Stress.edge_exists b
  obtain ⟨μ,u,v⟩ := Stress.positive_separation b
  obtain ⟨V,n,i,c,B,ψ,t⟩ := construct S l
  obtain ⟨e,p,_⟩ := t.vacuum_dimension j b k
  exact ⟨V,n,i,c,B,ψ,t,e,p,⟨μ,u,(from_spectrum (S:=S) j b u v).2.2 t⟩,t.active⟩

#print axioms Theory.vacuum_dimension
#print axioms Theory.unique
#print axioms finite_vacuum

end YMCS.Marked.InfiniteBox.Cylinder
