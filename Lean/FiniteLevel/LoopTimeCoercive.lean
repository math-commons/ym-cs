import LoopTimePoincare
/-!
# Equivalence of the Hamiltonian lower bound and the transfer gap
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

namespace Transfer
variable (A : CommonTime.Flow E)

open CommonTime

def Coercive (μ : ℝ) : Prop :=
  ∀ (x y : E), energyGraph A x y → excited A x → μ * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re

variable [CompleteSpace E] {μ : ℝ}

lemma rayleigh_zero {x y : support A} (h : energyGraph (reduced A) x y)
    (k : sharp (reduced A) μ x) :
    μ * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re := by
  have d := (strong A x).tendsto 0
  have e := (strong A y).tendsto 0
  rw [(reduced A).start] at d e
  refine le_of_tendsto_of_tendsto (((d.norm.pow 2).const_mul μ).mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))) ((Complex.continuous_re.continuousAt.tendsto.comp
      (d.inner (𝕜:=ℂ) e)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t p
  exact rayleigh_of_sharp A h k p

theorem gap_iff_coercive (μ : ℝ) :
    Gap (reduced A) μ ↔ Coercive (reduced A) μ := by
  refine ⟨fun g _ _ h b => rayleigh_zero A h (g _ b),fun c => ?_⟩
  have d : Dense (Submodule.span ℂ (Set.range (id : E → E)) : Set E) := by
    intro x
    exact subset_closure (Submodule.subset_span ⟨x,rfl⟩)
  refine (late_poincare A d μ).mpr fun x => (Eventually.of_forall fun n => ?_).frequently
  apply c _ _ (graph_shift _ (trial_graph A x) (n:ℝ≥0))
  rw [trial,← commute]
  exact delta_excited _ _

theorem hamiltonian_gap (μ : ℝ) :
    Gap (reduced A) μ ↔ ∀ x : (hamiltonian (reduced A)).domain,
      excited (reduced A) (x:support A) →
        μ * ‖(x:support A)‖^2 ≤ (⟪(x:support A),hamiltonian (reduced A) x⟫_ℂ).re := by
  rw [gap_iff_coercive]
  refine ⟨fun g x => g _ _ (hamiltonian_derivative _ x),?_⟩
  intro k x y h
  obtain ⟨z,v⟩ := (LinearPMap.mem_graph_iff' _).mp ((domain_iff _ x y).mpr h)
  cases v
  exact k z

end Transfer

#print axioms Transfer.rayleigh_zero
#print axioms Transfer.gap_iff_coercive
#print axioms Transfer.hamiltonian_gap

end YMCS.Torus.WilsonLoop.Time
