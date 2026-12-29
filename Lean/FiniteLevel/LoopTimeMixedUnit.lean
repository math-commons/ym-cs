import LoopTimeMixedGap
/-!
# The two sectors share one verified unit invariant vector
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

open Transfer
variable {K : Combined l u C S} {ψ : Test → E}
variable [CompleteSpace E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {A : Model S F} {B : CommonTime.Flow G} {χ : StateWord → G}


def base : Wire := Wire.basic History.empty 1 zero_lt_one

lemma empty_eval (C : Family) (l : ℕ) (i : Index) :
    eval C l i (.inl (Local.basic InfiniteBox.empty)) = eval C l i (.inr base) := by
  funext U
  change (Local.basic InfiniteBox.empty).fn l i U = read (C i) [] U
  rw [read_nil]
  simp only [Local.fn,Local.basic,InfiniteBox.empty,entry,Finset.univ_eq_empty,prod_empty]

omit [CompleteSpace E] in
lemma Realized.unit (h : Realized K ψ) :
    ψ (.inl (Local.basic InfiniteBox.empty)) = ψ (.inr base) := by
  apply h.ext
  intro y
  rw [h.inner,h.inner]
  refine tendsto_nhds_unique_of_eventuallyEq (K.limit _ _) (K.limit _ _) ?_
  exact Eventually.of_forall fun i => by simp only [matrix,empty_eval]

lemma base_realize (A : Model S F) :
    base.realize A = project A.flow A.vacuum := by
  apply Subtype.ext
  have p : A.vacuum ∈ Transfer.support A.flow := by
    rw [← A.fixed 1]
    exact in_support A.flow zero_lt_one _
  rw [project_mem A.flow p]
  change A.state (History.later 1 History.empty) = A.vacuum
  rw [History.later_empty]
  rfl

namespace Motion
omit [CompleteSpace E]
variable (a : Motion K ψ A B χ)
include a

theorem common_vacuum :
    a.J (χ InfiniteBox.empty) = a.I (project A.flow A.vacuum) := by
  rw [← base_realize,a.wires,← a.joint.unit]
  exact a.locals (Local.basic InfiniteBox.empty)

theorem vacuum : ‖a.J (χ InfiniteBox.empty)‖ = 1 ∧
    CommonTime.invariant a.D (a.J (χ InfiniteBox.empty)) := by
  exact ⟨(a.J.norm_map _).trans a.clovers.vacuum.1,
    fun t => (a.local_shift _ _).trans (congrArg a.J (a.clovers.vacuum.2 t))⟩

end Motion

end Mixed

#print axioms Mixed.empty_eval
#print axioms Mixed.Realized.unit
#print axioms Mixed.base_realize
#print axioms Mixed.Motion.common_vacuum
#print axioms Mixed.Motion.vacuum

end YMCS.Torus.WilsonLoop.Time
