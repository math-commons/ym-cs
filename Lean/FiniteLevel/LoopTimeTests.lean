import LoopTimeCountable
/-!
# Countable control of contact and the reduced generator family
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

open Transfer
variable [CompleteSpace E]

lemma Transfer.total_projected (F : CommonTime.Flow E) {I : Type} {u : I → E}
    (p : Dense (Submodule.span ℂ (Set.range u) : Set E)) :
    Dense (Submodule.span ℂ (Set.range (Transfer.project F ∘ u)) :
      Set (Transfer.support F)) := by
  let K := Submodule.span ℂ (Set.range (Transfer.project F ∘ u))
  have m : Submodule.span ℂ (Set.range u) ≤ K.comap (Transfer.project F).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (s:=Set.range (Transfer.project F ∘ u)) ⟨i,rfl⟩
  have c : (Submodule.span ℂ (Set.range u) : Set E) ⊆ Transfer.project F ⁻¹' closure (K : Set _) :=
    fun _ h => subset_closure (m h)
  intro x
  have z := closure_minimal c (isClosed_closure.preimage (Transfer.project F).continuous) (p x)
  change Transfer.project F x ∈ closure (K : Set _) at z
  rw [project_self] at z
  exact z

namespace Model
variable (A : Model S E)

def physical_probe := Transfer.project A.flow ∘ A.probe

theorem physical_generation : CommonTime.generates (reduced A.flow) A.physical_probe :=
  generates_of_total _ (total_projected _ A.total_probes)

theorem countable_support : NoJump S ↔ ∀ v, A.probe v ∈ Transfer.support A.flow := by
  refine ⟨fun h _ => A.full_support.mp h _,fun h => A.full_support.mpr fun x => ?_⟩
  have q : Submodule.span ℂ (Set.range A.probe) ≤ Transfer.support A.flow :=
    Submodule.span_le.mpr (by rintro _ ⟨y,rfl⟩; exact h y)
  exact closure_minimal q (support_closed A.flow) (A.total_probes x)

theorem countable_atoms : NoJump S ↔ ∀ v, distribution A.flow (A.probe v) (atom 0) = 0 := by
  simp only [no_atom,A.countable_support]

theorem countable_delay {s : ℝ≥0} (p : 0 < s) :
    NoJump S ↔ ∀ (i : ℕ) (v : TestWord),
      A.M i (A.flow.T s (A.probe v)) ∈ Transfer.support A.flow := by
  refine ⟨fun h _ _ => A.full_support.mp h _,fun h => (A.delayed_test p).mpr fun i x => ?_⟩
  rw [A.increment_zero_iff _ _ (A.delayed _ p),← A.shift]
  let B := (A.M i).comp (A.flow.T s)
  let K := Transfer.support A.flow
  have m : Submodule.span ℂ (Set.range A.probe) ≤ K.comap B.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact h i v
  have u : (Submodule.span ℂ (Set.range A.probe) : Set E) ⊆ B ⁻¹' (K : Set E) := m
  exact closure_minimal u ((support_closed A.flow).preimage B.continuous)
    (A.total_probes (A.state x))

include A in
theorem countable_steps {I : Type} {G : Grid I} {f : Filter I} {l : ℕ} {s : ℝ≥0}
    (a : G.HasLimit f l S) (h : 0 < s)
    (q : ∀ (i : ℕ) (v : TestWord), ∃ D : ℝ, G.StepBound f l i s (witness v) D) :
    NoJump S := by
  refine (A.countable_delay h).mpr fun i v => ?_
  obtain ⟨D,b⟩ := q i v
  rw [probe,A.shift]
  exact A.step_support a h b

end Model

#print axioms Transfer.total_projected
#print axioms Model.physical_generation
#print axioms Model.countable_support
#print axioms Model.countable_atoms
#print axioms Model.countable_delay
#print axioms Model.countable_steps

end YMCS.Torus.WilsonLoop.Time
