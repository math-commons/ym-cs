import LoopTimeWeights
/-!
# Countably many rational-gap Wilson histories are total even with contact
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

abbrev TestWord := List ((ℕ × ℕ) × ℕ)
def decode : TestWord → Sequence
  | [] => []
  | ((m,n),i)::v => ((m:ℝ≥0)/(↑(n+1:ℕ)),i)::decode v

def witness (v : TestWord) := record (decode v)
variable [CompleteSpace E]

namespace Model
variable (A : Model S E)

def probe (v : TestWord) := A.state (witness v)

lemma probe_eq (v : TestWord) : A.probe v = A.run (decode v) :=
  (A.ordered_action _).symm

lemma shifted_probe (t : ℝ≥0) (v : TestWord) (i : ℕ) :
    A.flow.T t (A.M i (A.probe v)) ∈ closure (Set.range A.probe) := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with h|h
  · apply subset_closure
    refine ⟨((0,0),i)::v,?_⟩
    rw [A.probe_eq,A.probe_eq,decode,run,Nat.cast_zero,zero_div,h]
  obtain ⟨m,k⟩ := Transfer.rational_times t
  refine isClosed_closure.mem_of_tendsto
    ((Transfer.orbit_continuous A.flow _ h).tendsto.comp k) ?_
  refine Eventually.of_forall fun n => subset_closure ⟨((m n,n),i)::v,?_⟩
  rw [A.probe_eq,A.probe_eq,decode,run]
  rfl

lemma in_closure (v : Sequence) : A.run v ∈ closure (Set.range A.probe) := by
  induction v with
  | nil => exact subset_closure ⟨[],rfl⟩
  | cons p v ih =>
    obtain ⟨t,i⟩ := p
    let f := (A.flow.T t).comp (A.M i)
    have u : Set.range A.probe ⊆ f ⁻¹' closure (Set.range A.probe) := by
      rintro _ ⟨w,rfl⟩
      exact A.shifted_probe t w i
    exact closure_minimal u (isClosed_closure.preimage f.continuous) ih

theorem total_probes : Dense (Submodule.span ℂ (Set.range A.probe) : Set E) := by
  let K := Submodule.span ℂ (Set.range A.probe)
  have u : Submodule.span ℂ (Set.range A.run) ≤ K.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact closure_mono (show Set.range A.probe ⊆ (K : Set E)
      from Submodule.subset_span) (A.in_closure v)
  exact fun x => closure_minimal u K.isClosed_topologicalClosure (A.cyclic x)
end Model

omit [CompleteSpace E] in
lemma generates_of_total (F : CommonTime.Flow E) {I : Type} {u : I → E}
    (p : Dense (Submodule.span ℂ (Set.range u) : Set E)) : CommonTime.generates F u := by
  apply top_unique
  intro x _
  refine closure_mono (Submodule.span_mono ?_) (p x)
  rintro _ ⟨i,rfl⟩
  exact ⟨(i,0),F.start _⟩

theorem Model.generated (A : Model S E) : CommonTime.generates A.flow A.probe :=
  generates_of_total _ A.total_probes

#print axioms Model.probe_eq
#print axioms Model.shifted_probe
#print axioms Model.in_closure
#print axioms Model.total_probes
#print axioms generates_of_total
#print axioms Model.generated

end YMCS.Torus.WilsonLoop.Time
