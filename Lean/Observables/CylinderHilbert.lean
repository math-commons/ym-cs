import CylinderForm

/-!
# The common Hilbert completion for fixed spatial periods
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

structure Realizes (l : ℕ) (φ : Word S → E) : Prop where
  inner : ∀ x y, ⟪φ x,φ y⟫_ℂ = kernel l y x
  dense : Dense (Submodule.span ℂ (Set.range φ) : Set E)

def Hilbert (S : Base) (l : ℕ) :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V),
    CompleteSpace V ∧ ∃ φ : Word S → V, Realizes l φ

theorem hilbert (S : Base) (l : ℕ) : Hilbert S l := by
  letI : PreInnerProductSpace.Core ℂ (Combinations S) := core l
  letI : SeminormedAddCommGroup (Combinations S) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℂ)
  letI : InnerProductSpace ℂ (Combinations S) := InnerProductSpace.ofCore (core l)
  let φ : Word S → Completion (Combinations S) :=
    fun x => Completion.coe' (Finsupp.single x (1:ℂ))
  refine ⟨Completion (Combinations S),inferInstance,inferInstance,inferInstance,φ,?_,?_⟩
  · intro x y
    exact (Completion.inner_coe (𝕜:=ℂ) (Finsupp.single x (1:ℂ)) (Finsupp.single y (1:ℂ))).trans
      (basis_inner l x y)
  refine Dense.mono ?_ (show Dense (Set.range (Completion.coe' (α:=(Combinations S)))) from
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

end YMCS.Marked.InfiniteBox.Cylinder
