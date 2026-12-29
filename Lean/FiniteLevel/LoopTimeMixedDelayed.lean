import LoopTimeMixedExtend
/-!
# Positive histories are total on the propagating Wilson space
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

namespace Wire

variable [CompleteSpace E] (A : Model S E)

def realize (w : Wire) : Transfer.support A.flow :=
  ⟨A.state w.story,by
    rw [story,← A.shift]
    exact in_support A.flow w.pos _⟩

lemma inner (v w : Wire) :
    ⟪realize A v,realize A w⟫_ℂ = overlap S v.story w.story :=
  A.basis.inner _ _

lemma evolve (w : Wire) (t : ℝ≥0) :
    realize A (w.later t) = (reduced A.flow).T t (realize A w) := by
  apply Subtype.ext
  rw [reduced_apply]
  change A.state (History.later (t+w.delay) w.x) = A.flow.T t (A.state w.story)
  rw [History.later_add,A.shift,story]

lemma delay_zero (x : History) :
    project A.flow (A.state x) ∈ closure (Set.range (realize A)) := by
  have t := (strong A.flow (project A.flow (A.state x))).tendsto 0
  rw [(reduced A.flow).start] at t
  refine isClosed_closure.mem_of_tendsto (t.mono_left (nhdsWithin_le_nhds
    (s:=Set.Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with s p
  refine subset_closure ⟨basic x s p,Subtype.ext ?_⟩
  rw [reduced_apply,propagate_project A.flow p,A.shift]
  rfl

theorem total : Dense (Submodule.span ℂ (Set.range (realize A)) : Set (Transfer.support A.flow)) := by
  let M := Submodule.span ℂ (Set.range (realize A))
  have p := total_projected A.flow A.basis.total
  have u : Submodule.span ℂ (Set.range (project A.flow ∘ A.state)) ≤ M.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact closure_mono (show Set.range (realize A) ⊆ (M : Set (Transfer.support A.flow)) from
      Submodule.subset_span) (delay_zero A x)
  exact fun x => closure_minimal u M.isClosed_topologicalClosure (p x)

end Wire

end Mixed

#print axioms Mixed.Wire.realize
#print axioms Mixed.Wire.inner
#print axioms Mixed.Wire.evolve
#print axioms Mixed.Wire.delay_zero
#print axioms Mixed.Wire.total

end YMCS.Torus.WilsonLoop.Time
