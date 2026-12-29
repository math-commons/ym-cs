import LoopTimeFixedMean
/-!
# An exact Poincaré criterion on individual Wilson histories averaged over one time unit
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

open CommonTime

namespace Transfer
variable (A : CommonTime.Flow E)

lemma graph_shift {x y : E} (h : energyGraph A x y) (s : ℝ≥0) :
    energyGraph A (A.T s x) (A.T s y) := by
  unfold energyGraph at *
  refine (((A.T s).continuous.tendsto _).comp h).congr fun r => ?_
  simp only [Function.comp_def,ContinuousLinearMap.map_smul_of_tower,map_sub,← A.law,add_comm s]

lemma graph_delta {x y : E} (h : energyGraph A x y) : energyGraph A (delta A x) (delta A y) :=
  (energySubspace A).sub_mem (show (x,y) ∈ energySubspace A from h)
    (show (A.T 1 x,A.T 1 y) ∈ energySubspace A from graph_shift A h 1)

variable [CompleteSpace E]

/-- A unit-slab difference and the corresponding Hamiltonian image. -/
def trial (x : E) := delta (reduced A) (average A 1 x)
def imageTrial (x : E) := delta (reduced A) (delta (reduced A) (project A x))

lemma trial_graph (x : E) : energyGraph (reduced A) (trial A x) (imageTrial A x) := by
  have h := (domain_iff _ _ _).mp (mean_graph A x 1)
  rw [diff_one] at h
  exact graph_delta _ h

def LateTest (μ : ℝ) (x : E) : Prop :=
  ∃ᶠ n : ℕ in atTop, Rayleigh (reduced A) μ (trial A x) (imageTrial A x) n

theorem late_poincare {I : Type} {u : I → E}
    (d : Dense (Submodule.span ℂ (Set.range u) : Set E)) (μ : ℝ) :
    Gap (reduced A) μ ↔ ∀ i, LateTest A μ (u i) := by
  constructor
  · intro g i
    exact (rayleigh_criterion A μ (trial_graph A (u i))).mp (g _ (delta_excited _ _))
  intro k
  have gen := generates_of_total (reduced A) (mean_total A zero_lt_one d)
  exact transfer _ gen fun i => (rayleigh_criterion A μ (trial_graph A (u i))).mpr (k i)

theorem trial_active {I : Type} {u : I → E}
    (d : Dense (Submodule.span ℂ (Set.range u) : Set E)) :
    Active (reduced A) ↔ ∃ i, trial A (u i) ≠ 0 := by
  have gen := generates_of_total (reduced A) (mean_total A zero_lt_one d)
  constructor
  · intro p
    by_contra h
    push Not at h
    exact trivial_of_constant _ gen h p
  rintro ⟨i,k⟩
  exact ⟨_,delta_excited _ _,k⟩

end Transfer

open Transfer

theorem Model.gap_iff_late [CompleteSpace E] (A : Model S E) (μ : ℝ) :
    Gap (reduced A.flow) μ ↔ ∀ v : TestWord, LateTest A.flow μ (A.probe v) :=
  late_poincare A.flow A.total_probes μ

theorem Model.active_iff_trial [CompleteSpace E] (A : Model S E) :
    Active (reduced A.flow) ↔ ∃ v : TestWord, trial A.flow (A.probe v) ≠ 0 :=
  trial_active A.flow A.total_probes

#print axioms Transfer.graph_shift
#print axioms Transfer.graph_delta
#print axioms Transfer.trial_graph
#print axioms Transfer.late_poincare
#print axioms Transfer.trial_active
#print axioms Model.gap_iff_late
#print axioms Model.active_iff_trial

end YMCS.Torus.WilsonLoop.Time
