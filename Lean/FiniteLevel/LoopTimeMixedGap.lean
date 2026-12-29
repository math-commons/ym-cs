import LoopTimeMixedMaps
/-!
# Strong continuity and sharp common gap and activity criteria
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

variable (a : Motion K ψ A B χ)
include a

open CommonTime
namespace Motion

lemma supported (x : Test) : ψ x ∈ Transfer.support a.D := by
  apply (at_zero_iff _ _).mp
  cases x with
  | inl v =>
    rw [← a.locals]
    simp only [a.local_shift]
    exact (a.J.continuous.comp (a.clovers.continuous _)).continuousAt
  | inr v =>
    rw [← a.wires]
    simp only [a.wires_shift]
    exact (a.I.continuous.comp (Transfer.strong _ _)).continuousAt

theorem strong (x : E) : Continuous (fun t => a.D.T t x) := by
  apply continuous_on_support
  have h : Submodule.span ℂ (Set.range ψ) ≤ Transfer.support a.D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact a.supported z
  exact closure_minimal h (support_closed _) (a.joint.total x)

omit [CompleteSpace E] in
theorem joint_active : Active a.D ↔ InfiniteBox.Survives l ∨ Signal S := by
  rw [← a.clovers.active,← A.signal_iff,activity a.D a.joint.total,
    activity B (Local.total a.clovers.products),activity _ (Wire.total A)]
  constructor
  · rintro ⟨v,h⟩
    cases v with
    | inl x => rw [← a.locals,ne_eq,delta_iso a.J a.local_shift] at h; exact Or.inl ⟨x,h⟩
    | inr x => rw [← a.wires,ne_eq,delta_iso a.I a.wires_shift] at h; exact Or.inr ⟨x,h⟩
  rintro (⟨x,h⟩|⟨x,h⟩)
  · exact ⟨.inl x,by rw [← a.locals,ne_eq,delta_iso a.J a.local_shift]; exact h⟩
  exact ⟨.inr x,by rw [← a.wires,ne_eq,delta_iso a.I a.wires_shift]; exact h⟩


variable [CompleteSpace G]

theorem gaps : Gap a.D μ ↔ Gap B μ ∧ Gap (reduced A.flow) μ := by
  refine ⟨fun b => ⟨restrict_gap a.J a.local_shift b,restrict_gap a.I a.wires_shift b⟩,?_⟩
  rintro ⟨b,c⟩
  apply CommonTime.transfer a.D (generates_of_total _ a.joint.total)
  rintro (x|x)
  · rw [← a.locals]
    exact (sharp_iso a.J a.local_shift _).mpr (b _ (delta_excited _ _))
  rw [← a.wires]
  exact (sharp_iso a.I a.wires_shift _).mpr (c _ (delta_excited _ _))

theorem criterion (p : 0 < μ) :
    Gap a.D μ ↔ InfiniteBox.Decay l μ ∧ Decay S μ := by
  rw [a.gaps,a.clovers.gap _ p,A.gap_iff_sparse p]

end Motion

end Mixed

#print axioms Mixed.Motion.supported
#print axioms Mixed.Motion.strong
#print axioms Mixed.Motion.joint_active
#print axioms Mixed.Motion.gaps
#print axioms Mixed.Motion.criterion

end YMCS.Torus.WilsonLoop.Time
