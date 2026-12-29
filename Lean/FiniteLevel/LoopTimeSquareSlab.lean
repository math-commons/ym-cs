import LoopTimeMoveTrial
/-!
# An exact gap test with squared norms, valid even with instantaneous loss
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

open Transfer CommonTime

def squareDeficit (μ : ℝ) (S : Data) (v : TestWord) :=
  μ^2 * trialSize S v 0 - (fourth S v 0).re

namespace Model
variable [CompleteSpace E] (A : Model S E) {μ : ℝ}

lemma state_in_closure (x : History) : A.state x ∈ closure (Set.range A.probe) := by
  obtain ⟨v,h⟩ := chronology x
  rw [← A.state_perm h,← A.ordered_action]
  exact A.in_closure v

lemma square_equivalence (v : TestWord) :
    squareDeficit μ S v ≤ 0 ↔ FullTest A.flow μ (A.probe v) := by
  rw [squareDeficit,A.trial_size,Nat.cast_zero,(reduced A.flow).start,sub_nonpos,
    A.fourth_zero,← derivative_defect]
  rfl

lemma all_full (h : ∀ v, squareDeficit μ S v ≤ 0) (x : History) :
    FullTest A.flow μ (A.state x) := by
  refine closure_minimal (t := {x | FullTest A.flow μ x}) ?_
    (full_closed A.flow μ) (A.state_in_closure x)
  rintro _ ⟨v,rfl⟩
  exact (A.square_equivalence _).mp (h v)

theorem squared_gap (p : 0 < μ) :
    Gap (reduced A.flow) μ ↔ ∀ v, squareDeficit μ S v ≤ 0 := by
  constructor
  · intro g v
    exact (A.square_equivalence _).mpr (full_of_gap _ p g _)
  intro h
  refine (A.slab_gap μ).mpr fun v => ?_
  rw [deficit,A.trial_size,A.trial_energy,Nat.cast_zero,(reduced A.flow).start,
    (reduced A.flow).start,sub_nonpos]
  refine square_to_rayleigh A.flow p (trial_graph _ _) (full_shift _ fun t _ => ?_)
  rw [probe,A.shift]
  exact A.all_full h _

end Model

#print axioms Model.state_in_closure
#print axioms Model.square_equivalence
#print axioms Model.all_full
#print axioms Model.squared_gap

end YMCS.Torus.WilsonLoop.Time
