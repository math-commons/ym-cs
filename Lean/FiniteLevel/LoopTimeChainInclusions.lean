import LoopTimeChainShift
/-!
# The two embedded sectors and the joint sector are invariant under all physical shifts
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

def wilson := B.L.comp b.W
def joint := B.L.comp b.V
def fieldEmbedding := B.joint.comp m.J

lemma state_W (x : History) :
    B.wilson (W.state x) = B.L (v (Panel.line x)) := congrArg B.L (b.lines x)

lemma state_C (x : Local) :
    B.fieldEmbedding (χ x.source) = B.L (v (Panel.clover x)) := congrArg B.L (b.local_vector x)

lemma action_W (j : ℕ) (x : F) : A.M j (B.wilson x) = B.wilson (W.M j x) := by
  change A.M j (B.L (b.W x)) = B.L (b.W _)
  rw [B.action]
  exact congrArg B.L (b.intertwine _ _)

lemma state_J (x : Test) : B.joint (ψ x) = B.L (v (Panel.test x)) :=
  congrArg B.L (b.joint _)

variable [CompleteSpace E]

variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

lemma evolve_W (t : ℝ≥0) (x : F) :
    (A.flow e a).T t (B.wilson x) = B.wilson (W.flow.T t x) := by
  have h : ((A.flow e a).T t).comp B.wilson.toContinuousLinearMap =
      B.wilson.toContinuousLinearMap.comp (W.flow.T t) := by
    apply ContinuousLinearMap.ext_on W.basis.total
    rintro _ ⟨z,rfl⟩
    change (A.flow e a).T t (B.wilson (W.state z)) = B.wilson (W.flow.T t (W.state z))
    rw [B.state_W,B.history_shift,W.shift,B.state_W]
  exact DFunLike.congr_fun h x

lemma evolve_C (t : ℝ≥0) (x : G) :
    (A.flow e a).T t (B.fieldEmbedding x) = B.fieldEmbedding (D.T t x) := by
  have h : ((A.flow e a).T t).comp B.fieldEmbedding.toContinuousLinearMap =
      B.fieldEmbedding.toContinuousLinearMap.comp (D.T t) := by
    apply ContinuousLinearMap.ext_on (Local.total m.clovers.products)
    rintro _ ⟨z,rfl⟩
    change (A.flow e a).T t (B.fieldEmbedding (χ z.source)) = B.fieldEmbedding (D.T t (χ z.source))
    rw [B.state_C,B.clover_shift,m.clovers.shifts.2]
    exact (B.state_C (z.later t)).symm
  exact DFunLike.congr_fun h x

lemma evolve_J (t : ℝ≥0) (x : O) :
    (A.flow e a).T t (B.joint x) = B.joint (m.D.T t x) := by
  have h : ((A.flow e a).T t).comp B.joint.toContinuousLinearMap =
      B.joint.toContinuousLinearMap.comp (m.D.T t) := by
    apply ContinuousLinearMap.ext_on m.joint.total
    rintro _ ⟨z,rfl⟩
    change (A.flow e a).T t (B.joint (ψ z)) = B.joint (m.D.T t (ψ z))
    rw [B.state_J,m.moves,B.state_J]
    cases z with
    | inl p => exact B.clover_shift e a p t
    | inr w =>
      have d : (w.later t).story = later t w.story :=
        History.later_add t w.delay w.x
      change _ = B.L (v (Panel.line (w.later t).story))
      rw [d]
      exact B.history_shift e a w.story t
  exact DFunLike.congr_fun h x

end Lift

end Chains
end Mixed

#print axioms Mixed.Chains.Lift.state_W
#print axioms Mixed.Chains.Lift.state_C
#print axioms Mixed.Chains.Lift.action_W
#print axioms Mixed.Chains.Lift.state_J
#print axioms Mixed.Chains.Lift.evolve_W
#print axioms Mixed.Chains.Lift.evolve_C
#print axioms Mixed.Chains.Lift.evolve_J

end YMCS.Torus.WilsonLoop.Time
