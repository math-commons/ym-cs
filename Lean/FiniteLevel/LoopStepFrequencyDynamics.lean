import LoopStepFrequencyNet
/-!
# Uniform convergence of the rescaled real-time matrix elements on compact sets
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

namespace Frequency.Exact

variable {ι : Type*} {l : Filter ι} {μ : ι → Measure PhasePlane} {ν : Measure PhasePlane}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : Exact l μ ν)
include h

theorem compact {F : PhasePlane × PhasePlane → ℂ} (c : Continuous F)
    (b : ∀ y x, ‖F (y,x)‖ ≤ 1) {K : Set PhasePlane} (k : IsCompact K) :
    TendstoUniformlyOn (fun i y => ∫ x, F (y,x) ∂μ i)
      (fun y => ∫ x, F (y,x) ∂ν) l K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε e => ?_
  have cv (y : PhasePlane) : Continuous (fun x => F (y,x)) :=
    c.comp (continuous_const.prodMk continuous_id)
  have p : 0 < ν.real Set.univ + 1 := by have : 0 ≤ ν.real Set.univ := measureReal_nonneg; linarith
  let η := ε / 8 / (ν.real Set.univ + 1)
  have ep : 0 < η := by unfold η; positivity
  have eq : η * (ν.real Set.univ + 1) = ε/8 := div_mul_cancel₀ _ p.ne'
  obtain ⟨w,r⟩ := carve ν (by positivity : 0 < ε/8)
  obtain ⟨t,f,a⟩ := net c k w ep
  have e₀ : ∀ᶠ i in l, ∀ z ∈ t, dist (∫ x, F (z,x) ∂μ i) (∫ x, F (z,x) ∂ν) < ε/8 :=
    (eventually_all_finite f).mpr fun z _ =>
      Metric.tendsto_nhds.mp (h.phase (cv z) (b z)) (ε/8) (by positivity)
  filter_upwards [e₀,(h.tail w).eventually (gt_mem_nhds r),
    h.mass.eventually (gt_mem_nhds (lt_add_one (ν.real Set.univ)))] with i j wi m
  intro y hy
  obtain ⟨z,hz,q⟩ := a y hy
  have t₁ := w.net_error ν (cv y) (cv z) (b y) (b z) ep q
  have t₂ := w.net_error (μ i) (cv y) (cv z) (b y) (b z) ep q
  rw [dist_comm]
  refine lt_of_le_of_lt (dist_triangle4 _ (∫ x, F (z,x) ∂μ i) (∫ x, F (z,x) ∂ν) _) ?_
  rw [dist_comm _ (∫ x, F (y,x) ∂ν)]
  linarith [mul_lt_mul_of_pos_left m ep,j z hz]

/-- Spectral coordinates are (E,p). The phase parameter is (x,t). -/
theorem real_time {K : Set PhasePlane} (k : IsCompact K) :
    TendstoUniformlyOn (fun i (y : PhasePlane) =>
      ∫ x, Complex.exp (((y.1*x.2-y.2*x.1:ℝ):ℂ)*Complex.I) ∂μ i)
      (fun y => ∫ x, Complex.exp (((y.1*x.2-y.2*x.1:ℝ):ℂ)*Complex.I) ∂ν) l K := by
  let F : PhasePlane × PhasePlane → ℂ := fun z =>
    Complex.exp (((z.1.1*z.2.2-z.1.2*z.2.1:ℝ):ℂ)*Complex.I)
  have c : Continuous F := by unfold F; fun_prop
  exact h.compact c (by intro y x; simp [F, Complex.norm_exp,Complex.mul_re]) k

end Frequency.Exact

end Step

#print axioms Step.Frequency.Exact.compact
#print axioms Step.Frequency.Exact.real_time

end YMCS.Torus.WilsonLoop.Time
