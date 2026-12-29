import LoopStepFrequencyVague
/-!
# A finite spectral net for jointly continuous phases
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

namespace Frequency

variable {F : PhasePlane × PhasePlane → ℂ} {K : Set PhasePlane}

theorem net (c : Continuous F) (k : IsCompact K) (w : Cut)
    {η : ℝ} (e : 0 < η) :
    ∃ t : Set PhasePlane, t.Finite ∧ ∀ y ∈ K, ∃ z ∈ t,
      ∀ x ∈ tsupport w.ρ, dist (F (y,x)) (F (z,x)) < η := by
  have s : IsCompact (tsupport w.ρ) := w.support
  obtain ⟨δ,p,g⟩ := Metric.uniformContinuousOn_iff.mp
    ((k.prod s).uniformContinuousOn_of_continuous c.continuousOn) η e
  obtain ⟨t,a,f,b⟩ := Metric.finite_approx_of_totallyBounded k.totallyBounded δ p
  refine ⟨t,f,fun y hy => ?_⟩
  obtain ⟨z,q⟩ := Set.mem_iUnion.mp (b hy)
  obtain ⟨hz,d⟩ := Set.mem_iUnion.mp q
  refine ⟨z,hz,fun x hx => g _ ⟨hy,hx⟩ _ ⟨a hz,hx⟩ ?_⟩
  rw [Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp d) ((dist_self x).trans_lt p)

variable (ν : Measure PhasePlane) [IsFiniteMeasure ν]

theorem Cut.net_error (w : Cut) {f g : PhasePlane → ℂ}
    (c : Continuous f) (d : Continuous g) (b : ∀ x, ‖f x‖ ≤ 1) (a : ∀ x, ‖g x‖ ≤ 1)
    {η : ℝ} (e : 0 < η) (u : ∀ x ∈ tsupport w.ρ, dist (f x) (g x) < η) :
    dist (∫ x, f x ∂ν) (∫ x, g x ∂ν) ≤ η * ν.real Set.univ + 2 * w.tail ν := by
  have ir : Integrable (fun x => 1 - w.ρ x) ν :=
    (integrable_const _).sub (w.cont.integrable_of_hasCompactSupport w.support)
  have ip : Integrable (fun x => η + 2*(1 - w.ρ x)) ν :=
    (integrable_const η).add (ir.const_mul 2)
  have j : (∫ x, η + 2*(1 - w.ρ x) ∂ν) = η * ν.real Set.univ + 2 * w.tail ν := by
    rw [integral_add (integrable_const _) (ir.const_mul 2),integral_const,
      integral_const_mul,smul_eq_mul,mul_comm _ η,tail]
  rw [dist_eq_norm,← integral_sub
    (Integrable.of_bound c.aestronglyMeasurable 1 (Eventually.of_forall b))
    (Integrable.of_bound d.aestronglyMeasurable 1 (Eventually.of_forall a)),← j]
  refine norm_integral_le_of_norm_le ip (Eventually.of_forall fun x => ?_)
  change ‖f x - g x‖ ≤ η + 2*(1 - w.ρ x)
  by_cases h : x ∈ tsupport w.ρ
  · rw [← dist_eq_norm]
    exact (u x h).le.trans (le_add_of_nonneg_right (by
      have := sub_nonneg.mpr (w.range x).2; positivity))
  · rw [image_eq_zero_of_notMem_tsupport h]
    linarith [norm_sub_le (f x) (g x),b x,a x]

end Frequency

end Step

#print axioms Step.Frequency.net
#print axioms Step.Frequency.Cut.net_error

end YMCS.Torus.WilsonLoop.Time
