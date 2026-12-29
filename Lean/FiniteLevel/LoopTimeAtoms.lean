import LoopTimeMeasure
/-!
# Spectral endpoint atoms from the right limit and infinite-time limit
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

variable [CompleteSpace E]
def atom (r : ℝ) := {z : Band | z.val = r}

lemma atom_measurable (r : ℝ) : MeasurableSet (atom r) :=
  measurableSet_eq_fun measurable_subtype_coe measurable_const

lemma mode_right (z : Band) :
    Tendsto (fun t : ℝ≥0 => z.val ^ (t:ℝ)) (𝓝[>] 0)
      (𝓝 ((atom 0)ᶜ.indicator (1 : Band → ℝ) z)) := by
  by_cases h : z.val = 0
  · rw [Set.indicator_of_notMem (show z ∉ (atom 0)ᶜ from fun k => k h),h]
    apply Tendsto.congr' _ (tendsto_const_nhds (x:=(0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with t u
    exact (Real.zero_rpow (ne_of_gt (show (0:ℝ) < t from u))).symm
  rw [Set.indicator_of_mem (show z ∈ (atom 0)ᶜ from h)]
  have e : Tendsto (fun t : ℝ≥0 => (t:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    NNReal.continuous_coe.continuousWithinAt
  simpa only [Function.comp_def,Real.rpow_zero,Pi.one_apply] using
    (Real.continuousAt_const_rpow h).tendsto.comp e

lemma mode_infty (z : Band) :
    Tendsto (fun t : ℝ≥0 => z.val ^ (t:ℝ)) atTop
      (𝓝 ((atom 1).indicator (1 : Band → ℝ) z)) := by
  rcases z.property.2.eq_or_lt with h|h
  · rw [Set.indicator_of_mem (show z ∈ atom 1 from h),h]
    simp
  rw [Set.indicator_of_notMem (show z ∉ atom 1 from h.ne)]
  have e : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  exact (tendsto_rpow_atTop_of_base_lt_one _ (neg_one_lt_zero.trans_le z.property.1) h).comp e

lemma mode_limit (x : E) {f : Filter ℝ≥0} [f.IsCountablyGenerated] {U : Set Band}
    (h : MeasurableSet U)
    (k : ∀ z : Band, Tendsto (fun t : ℝ≥0 => z.val ^ (t:ℝ)) f
      (𝓝 (U.indicator (1 : Band → ℝ) z))) :
    Tendsto (fun t => (⟪x,A.T t x⟫_ℂ).re) f (𝓝 ((distribution A x).real U)) := by
  simp only [← spectral,← integral_indicator_one h]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun t => (mode t).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun z => ?_)
    (integrable_const _) (Eventually.of_forall k)
  change ‖mode t z‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (mode_nonneg _ _)]
  exact mode_le _ _

theorem zero_atom (x : E) :
    (distribution A x).real (atom 0) = ‖x - (project A x:E)‖^2 := by
  have v := mode_limit A x (atom_measurable 0).compl mode_right
  rw [measureReal_compl (atom_measurable 0),mass] at v
  have w := (Complex.continuous_re.tendsto _).comp (weak_limit A x x)
  have e := tendsto_nhds_unique v w
  simp only [← RCLike.re_to_complex,inner_self_eq_norm_sq] at e
  rw [← contact_weight]
  linarith only [e]

theorem no_atom (x : E) : distribution A x (atom 0) = 0 ↔ x ∈ support A := by
  rw [← measureReal_eq_zero_iff,zero_atom,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,eq_comm]
  exact Submodule.starProjection_eq_self_iff

theorem late_limit (x : E) :
    Tendsto (fun t => (⟪x,A.T t x⟫_ℂ).re) atTop (𝓝 ((distribution A x).real (atom 1))) :=
  mode_limit A x (atom_measurable 1) mode_infty

end Transfer

#print axioms Transfer.atom_measurable
#print axioms Transfer.mode_right
#print axioms Transfer.mode_infty
#print axioms Transfer.mode_limit
#print axioms Transfer.zero_atom
#print axioms Transfer.no_atom
#print axioms Transfer.late_limit

end YMCS.Torus.WilsonLoop.Time
