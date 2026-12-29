import BoxStateForm

/-!
# One complex Hilbert space with dense span of positive-time clover states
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

structure Realizes (l : ℕ) (φ : StateWord → E) : Prop where
  inner : ∀ x y, ⟪φ x,φ y⟫_ℂ = kernel l y x
  dense : Dense (Submodule.span ℂ (Set.range φ) : Set E)

def Hilbert (l : ℕ) :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V),
    CompleteSpace V ∧ ∃ φ : StateWord → V, Realizes l φ

theorem hilbert (z : Scalar l r) : Hilbert l := by
  letI : PreInnerProductSpace.Core ℂ Combinations := core z
  letI : SeminormedAddCommGroup Combinations :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℂ)
  letI : InnerProductSpace ℂ Combinations := InnerProductSpace.ofCore (core z)
  let φ : StateWord → Completion Combinations :=
    fun x => Completion.coe' (Finsupp.single x (1:ℂ))
  refine ⟨Completion Combinations,inferInstance,inferInstance,inferInstance,φ,?_,?_⟩
  · intro x y
    exact (Completion.inner_coe (𝕜:=ℂ) (Finsupp.single x (1:ℂ)) (Finsupp.single y (1:ℂ))).trans
      (basis_inner l x y)
  refine Dense.mono ?_ (show Dense (Set.range (Completion.coe' (α:=Combinations))) from
    Completion.denseRange_coe)
  rintro _ ⟨f,rfl⟩
  let U := Submodule.span ℂ (Set.range φ)
  change Completion.coe' f ∈ U
  induction f using Finsupp.induction with
  | zero => exact U.zero_mem
  | single_add x c f _ _ ih =>
    rw [Completion.coe_add]
    apply U.add_mem _ ih
    have a : φ x ∈ U := Submodule.subset_span (Set.mem_range_self _)
    have i : Finsupp.single x c = c • (Finsupp.single x (1:ℂ)) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [i,Completion.coe_smul]
    exact U.smul_mem _ a

#print axioms hilbert

end YMCS.Marked.InfiniteBox
