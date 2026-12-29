import LoopTimeSwapActive
/-!
# Embedding both earlier sectors in the propagating space and preserving their signals
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Chains
open Corridor


variable {R : Kernel l u C} {ω : Chain u → E}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {P : Panel.Kernel l u C} {v : Panel.Labelled → H}
variable {A : System R ω} 

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {O : Type} [NormedAddCommGroup O] [InnerProductSpace ℂ O]
variable {K : Combined l u C S} {ψ : Test → O} {W : Model S F}
variable {D : CommonTime.Flow G} {χ : StateWord → G}
variable {m : Motion K ψ W D χ} {b : Panel.Embedding m P v}

namespace Lift
variable (B : Lift A b.toRepresentation)
include B

variable [CompleteSpace E]

variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a


open Transfer CommonTime
variable [CompleteSpace O]

lemma joint_supported (x : O) : B.joint x ∈ Transfer.support (A.flow e a) := by
  apply (at_zero_iff _ _).mp
  simp only [B.evolve_J e a]
  exact (B.joint.continuous.comp (m.strong x)).continuousAt

def physical : O →ₗᵢ[ℂ] Transfer.support (A.flow e a) where
  toFun x := ⟨B.joint x,B.joint_supported e a x⟩
  map_add' x y := Subtype.ext (map_add B.joint x y)
  map_smul' z x := Subtype.ext (map_smul B.joint z x)
  norm_map' x := B.joint.norm_map x

lemma propagate (t : ℝ≥0) (x : O) :
    (reduced (A.flow e a)).T t (B.physical e a x) = B.physical e a (m.D.T t x) :=
  Subtype.ext ((reduced_apply _ _ _).trans (B.evolve_J e a t x))

theorem sufficient (h : InfiniteBox.Survives l ∨ Signal S) :
    Active (reduced (A.flow e a)) := by
  obtain ⟨i,k⟩ := (activity m.D m.joint.total).mp (m.joint_active.mpr h)
  exact ⟨_,delta_excited _ _,fun p => k ((delta_iso (B.physical e a) (B.propagate e a) (ψ i)).mp p)⟩

end Lift

end Chains
end Mixed

#print axioms Mixed.Chains.Lift.joint_supported
#print axioms Mixed.Chains.Lift.propagate
#print axioms Mixed.Chains.Lift.sufficient

end YMCS.Torus.WilsonLoop.Time
