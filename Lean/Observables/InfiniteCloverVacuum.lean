import SlabRankDimension

/-!
# Vacuum dimension and uniqueness under the one-state thermal test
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

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable [CompleteSpace E]

def UniqueVacuum (A : CommonTime.Flow E) (φ : StateWord → E) :=
  ∀ x, invariant A x → ∃ c : ℂ, c • φ empty = x

theorem Theory.vacuum_dimension (t : Theory l A φ) (s : Scalar l r) :
    FiniteDimensional ℂ (fixedSpace A) ∧
      1 ≤ Module.finrank ℂ (fixedSpace A) ∧ Module.finrank ℂ (fixedSpace A) ≤ r^2 := by
  obtain ⟨_,_,d,_,f,p,q,v,a⟩ := s
  obtain ⟨h,k⟩ := t.invariant_bound f a p v
  have u : (⟨φ empty,(fixed_iff _).mpr t.vacuum.2⟩ : fixedSpace A) ≠ 0 := by
    intro y
    have j : φ empty = 0 := congrArg Subtype.val y
    simpa [j] using t.vacuum.1
  haveI : Nontrivial (fixedSpace A) := ⟨_,_,u⟩
  exact ⟨h,Module.finrank_pos,k.trans (Nat.pow_le_pow_left q 2)⟩

theorem Theory.unique (t : Theory l A φ) (s : Scalar l 1) : UniqueVacuum A φ := by
  obtain ⟨_,a,b⟩ := t.vacuum_dimension s
  have h : Module.finrank ℂ (fixedSpace A) = 1 := le_antisymm (by simpa using b) a
  let w : fixedSpace A := ⟨φ empty,(fixed_iff _).mpr t.vacuum.2⟩
  have y : w ≠ 0 := by
    intro e
    have j : φ empty = 0 := congrArg Subtype.val e
    simpa [j] using t.vacuum.1
  have g := (finrank_eq_one_iff_of_nonzero w y).mp h
  intro x p
  let v : fixedSpace A := ⟨x,(fixed_iff _).mpr p⟩
  obtain ⟨c,k⟩ := Submodule.mem_span_singleton.mp
    (show v ∈ Submodule.span ℂ {w} by rw [g];trivial)
  exact ⟨c,congrArg Subtype.val k⟩

theorem Theory.two_cubes_unique (t : Theory l A φ) {S R : ℝ} (p : 0 < S) (v : 0 < R)
    (q : Five.Exterior.Slab.TwoCubes 1 l S R) : UniqueVacuum A φ :=
  t.unique (two_cubes_scalar p v q)

theorem scalar_theory (s : Scalar l r) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V),
      CompleteSpace V ∧ ∃ (B : CommonTime.Flow V) (ψ : StateWord → V),
      Theory l B ψ ∧ FiniteDimensional ℂ (fixedSpace B) ∧
      1 ≤ Module.finrank ℂ (fixedSpace B) ∧ Module.finrank ℂ (fixedSpace B) ≤ r^2 ∧
      (∃ μ, 0 < μ ∧ Gap B μ) ∧ (Active B ↔ Survives l) := by
  obtain ⟨⟨_,_,V,n,i,c,B,ψ,t⟩,μ,p,h⟩ := scalar_gap s
  obtain ⟨a,b,d⟩ := t.vacuum_dimension s
  exact ⟨V,n,i,c,B,ψ,t,a,b,d,⟨μ,p,h t⟩,t.active⟩

#print axioms Theory.vacuum_dimension
#print axioms Theory.unique
#print axioms Theory.two_cubes_unique
#print axioms scalar_theory

end YMCS.Marked.InfiniteBox
