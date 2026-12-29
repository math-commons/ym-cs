import LoopStepEvolution
/-!
# Decay from arbitrarily large fixed smoothing scales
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

namespace Step
open Reference Vacuum.Forest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {f : Filter ι} {a : ι → E}

/-- The deformation may be chosen separately for each requested integrated gain. -/
def Suppressed (f : Filter ι) (a : ι → E) : Prop :=
  ∀ M : ℝ, ∃ e : ι → ℝ, Tendsto e f (𝓝 0) ∧
    ∀ᶠ i in f, ∃ (Y : ℝ → E) (P : ℝ → ℝ), Y 0 = a i ∧ ‖Y 1‖ ≤ 1 ∧ M ≤ P 1 ∧
      Evolution Y P (e i)

theorem Suppressed.zero (h : Suppressed f a) : Tendsto a f (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  obtain ⟨M,b⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
    (half_pos pe)).exists
  obtain ⟨e,he,c⟩ := h M
  filter_upwards [he.eventually_lt_const (half_pos pe),c] with i hi k
  obtain ⟨Y,P,y,p,u,z⟩ := k
  rw [dist_zero_right,← y]
  exact (z.endpoint p).trans_lt ((add_lt_add ((Real.exp_le_exp.mpr
    (neg_le_neg u)).trans_lt b) hi).trans_eq (add_halves ε))

theorem Suppressed.uniform {K : ℕ → ℝ} (grow : Tendsto K atTop atTop)
    (q : ∀ n, ∃ e : ι → ℝ, Tendsto e f (𝓝 0) ∧
      ∀ᶠ i in f, ∃ (Y : ℝ → E) (P : ℝ → ℝ), Y 0 = a i ∧ ‖Y 1‖ ≤ 1 ∧ K n ≤ P 1 ∧
        Evolution Y P (e i)) : Suppressed f a := by
  intro M
  obtain ⟨n,l⟩ := (grow.eventually (eventually_ge_atTop M)).exists
  obtain ⟨e,g,h⟩ := q n
  refine ⟨e,g,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨Y,P,y,p,u,z⟩ := hi
  exact ⟨Y,P,y,p,l.trans u,z⟩

end Step

#print axioms Step.Suppressed.zero
#print axioms Step.Suppressed.uniform

end YMCS.Torus.WilsonLoop.Time
