import LoopTimeChainProgram
/-!
# Every clover–Wilson–clover cylinder has its actual joint matrix-element limit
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

theorem clover_reading (p q : Program u) (h : Exact p) (k : Exact q) (x y : Local) :
    Tendsto (fun i => site l i (lattice_op C i p (x.fn l i)) (lattice_op C i q (y.fn l i))) u
      (𝓝 ⟪A.execute e a p (B.fieldEmbedding (χ x.source)),
          A.execute e a q (B.fieldEmbedding (χ y.source))⟫_ℂ) := by
  rw [B.state_C,B.state_C,B.state,B.state]
  simpa only [B.clovers] using A.reading e a p q h k (B.repr (Panel.clover x))
    (B.repr (Panel.clover y))

theorem vacuum : B.fieldEmbedding (χ InfiniteBox.empty) = B.wilson W.vacuum ∧
    CommonTime.invariant (A.flow e a) (B.wilson W.vacuum) ∧ ‖B.wilson W.vacuum‖ = 1 := by
  refine ⟨?_,fun t => (B.evolve_W e a _ _).trans (congrArg B.wilson (W.fixed _)),
    (B.wilson.norm_map _).trans W.vacuum_unit⟩
  change B.L (b.V (m.J _)) = B.L (b.W _)
  rw [m.common_vacuum,b.physical]
  have p : W.vacuum ∈ Transfer.support W.flow := by
    rw [← W.fixed 1]
    exact Transfer.in_support W.flow zero_lt_one _
  rw [Transfer.project_mem _ p]

end Lift

def Extended (b : Panel.Representation P v) :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
    (R : Kernel l u C) (ω : Chain u → E) (A : System R ω), Nonempty (Lift A b)

theorem extend_site (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
    (b : Panel.Representation P v) : Extended b := by
  obtain ⟨R⟩ := kernel e a
  obtain ⟨X,n,j,d,ω,h⟩ := R.hilbert
  obtain ⟨A⟩ := h.system
  exact ⟨X,n,j,d,R,ω,A,lift e a A b⟩

def WithHistories (m : Motion K ψ W D χ) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (P : Panel.Kernel l u C) (v : Panel.Labelled → H)
    (b : Panel.Embedding m P v), Extended b.toRepresentation

theorem extend_joint (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
    (m : Motion K ψ W D χ) : WithHistories m := by
  obtain ⟨X,n,j,d,P,v,b⟩ := Panel.insertions m e a
  exact ⟨X,n,j,d,P,v,b.some,extend_site e a b.some.toRepresentation⟩

end Chains
end Mixed

#print axioms Mixed.Chains.Lift.clover_reading
#print axioms Mixed.Chains.Lift.vacuum
#print axioms Mixed.Chains.extend_site
#print axioms Mixed.Chains.extend_joint

end YMCS.Torus.WilsonLoop.Time
