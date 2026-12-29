import SectorAlgebra
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Splitting the empty vector into simultaneous stationary eigenvectors
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}
open SpectralPair (deviation)
variable {α β₀ δ ε : ℝ} {f₁ f₂ : ℕ → Packet}

open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right adjoint_adjoint)

def actionOn (e : Represents A φ R₀) (g : Theory l A φ) (x : Packet) :
    Module.End ℂ (fixedSpace A) :=
  (R₀ (state A φ x)).toLinearMap.restrict fun _ h =>
    (fixed_iff _).mpr (e.fixed g _ ((fixed_iff _).mp h))

lemma action_symmetric (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (x : Packet) : (actionOn e g x).IsSymmetric :=
  (e.symm g (b₀:=state A φ x) (fun v => positive p g v x)).restrict_invariant _

lemma action_commutes (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (x y : Packet) : Commute (actionOn e g x) (actionOn e g y) := by
  apply LinearMap.ext
  intro u
  exact Subtype.ext (e.commute p g (state A φ y) (state A φ x) u)

def Joint (A : CommonTime.Flow E) (φ : StateWord → E) (R : E →L[ℂ] E →L[ℂ] E)
    (χ : Packet → ℂ) (v : E) :=
  invariant A v ∧ ∀ x, R (state A φ x) v = χ x • v

structure Sectors (A : CommonTime.Flow E) (φ : StateWord → E) (R : E →L[ℂ] E →L[ℂ] E)
    (m : ℕ) where
  rates : Fin m → Packet → ℂ
  vec : Fin m → E
  inj : Function.Injective rates
  live : ∀ j, vec j ≠ 0
  joint : ∀ j, Joint A φ R (rates j) (vec j)
  total : ∑ j, vec j = φ empty

theorem sectors (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀) :
    ∃ m, Nonempty (Sectors A φ R₀ m) := by
  haveI := (FourStrip.dimension p g).1
  let Q := fun χ : Packet → ℂ => ⨅ x, Module.End.eigenspace (actionOn e g x) (χ x)
  have j : iSup Q = ⊤ := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
    (action_symmetric p g e) (fun x y _ => action_commutes p g e x y)
  let Ω : fixedSpace A := ⟨φ empty,(fixed_iff _).mpr g.vacuum.2⟩
  obtain ⟨f,h,t⟩ := (Submodule.mem_iSup_iff_exists_finsupp Q Ω).mp
    (show Ω ∈ iSup Q from j.symm ▸ Submodule.mem_top)
  let w := (Fintype.equivFin f.support).symm
  refine ⟨_,⟨fun i => (w i).val,fun i => (f (w i).val).val,
    fun _ _ k => w.injective (Subtype.ext k),?_,?_,?_⟩⟩
  · intro i q
    exact (Finsupp.mem_support_iff.mp (w i).property) (Subtype.ext q)
  · intro i
    refine ⟨(fixed_iff _).mp (f _).property,fun x => ?_⟩
    have a := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (h (w i)) x)
    exact congrArg Subtype.val a
  · have a : ∑ i, f (w i).val = Ω := by
      rw [Equiv.sum_comp w (fun j : f.support => f j.val)]
      exact (Finset.sum_subtype f.support (fun _ => Iff.rfl) f).symm.trans t
    rw [← Submodule.coe_sum,a]

#print axioms action_symmetric
#print axioms action_commutes
#print axioms sectors

end YMCS.Marked.InfiniteBox.Multiples
