import BeamCut
/-!
# Full positive-time decay with the exact spectral cutoff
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


open scoped ENNReal NNReal BoundedContinuousFunction
variable {n : ℕ} {a : ℝ}

variable {ι : Type*} {l : Filter ι} {U : ι → FiniteMeasure Band} {μ : FiniteMeasure Band}

variable {t s : ℝ}

variable {r K : ℝ}

lemma mass_zero (μ : FiniteMeasure Band) : heat μ 0 = (μ:Measure Band).real Set.univ := by
  simp [heat]

lemma still_measure : MeasurableSet still :=
  (isClosed_eq continuous_subtype_val continuous_const).measurableSet

theorem Cut.decay (h : Cut μ r) (p : 0 ≤ r) (q : 0 < t) :
    heat μ t - (μ:Measure Band).real still ≤ heat μ 0 * r^t := by
  let I : Band → ℝ := still.indicator (fun _ => 1)
  have w : Integrable I (μ:Measure Band) := (integrable_const _).indicator still_measure
  have d : (∫ x, I x ∂(μ:Measure Band)) = (μ:Measure Band).real still := by
    rw [show I = _ from rfl,integral_indicator still_measure,setIntegral_const,smul_eq_mul,mul_one]
  rw [← d,heat,← integral_sub (kernel_int μ q.le) w,mass_zero,← smul_eq_mul,← integral_const]
  refine integral_mono_ae ((kernel_int μ q.le).sub w) (integrable_const _) ?_
  filter_upwards [h] with x hx
  change (x:ℝ)^t - still.indicator (fun _ => (1:ℝ)) x ≤ r^t
  rcases x.2.2.eq_or_lt with u|u
  · rw [Set.indicator_of_mem (show x ∈ still from u),u,Real.one_rpow,sub_self]
    exact Real.rpow_nonneg p _
  rw [Set.indicator_of_notMem (show x ∉ still from u.ne),sub_zero]
  exact Real.rpow_le_rpow x.2.1 (hx u) q.le

lemma still_lower (μ : FiniteMeasure Band) (q : 0 < t) :
    (μ:Measure Band).real still ≤ heat μ t :=
  le_of_tendsto (stationary_edge μ) ((eventually_ge_atTop t).mono
    (fun _ d => decreasing μ q d))

theorem falls_iff (μ : FiniteMeasure Band) (p : 0 ≤ r) : Falls μ r ↔ Cut μ r := by
  refine ⟨fun h => h.cut p,fun h => ⟨heat μ 0 * r,Eventually.of_forall fun n => ?_⟩⟩
  have y := h.decay p (show 0 < (n:ℝ)+1 by positivity)
  rw [Real.rpow_add_one' p (by positivity),Real.rpow_natCast] at y
  linarith [still_lower μ (show 0 < (n:ℝ)+2 by positivity)]

#print axioms Cut.decay
#print axioms still_lower
#print axioms falls_iff

end Beam
end YMCS.Torus.WilsonLoop.Time
