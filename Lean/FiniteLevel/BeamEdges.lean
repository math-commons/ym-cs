import BeamRound
/-!
# Contact weight and the stationary part of the charged limit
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

def live : Set Band := {x | 0 < (x:ℝ)}
def still : Set Band := {x | (x:ℝ) = 1}

lemma limit_set {l : Filter ℝ} [l.IsCountablyGenerated] (μ : FiniteMeasure Band)
    {s : Set Band} (hs : MeasurableSet s) (hp : ∀ᶠ t in l, 0 < t)
    (h : ∀ x : Band, Tendsto (fun t : ℝ => (x:ℝ)^t) l
      (𝓝 (s.indicator (fun _ => (1:ℝ)) x))) :
    Tendsto (heat μ) l (𝓝 ((μ:Measure Band).real s)) := by
  have a := tendsto_integral_filter_of_dominated_convergence (μ:=(μ:Measure Band))
    (F:=fun t : ℝ => fun x : Band => (x:ℝ)^t)
    (f:=s.indicator (fun _ => (1:ℝ))) (fun _ => (1:ℝ))
    (hp.mono fun _ ht => (smooth_kernel ht.le).aestronglyMeasurable)
    (hp.mono fun _ ht => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg x.2.1 _)]
      exact Real.rpow_le_one x.2.1 x.2.2 ht.le)
    (integrable_const _) (Eventually.of_forall h)
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at a
  exact a

theorem positive_edge (μ : FiniteMeasure Band) :
    Tendsto (heat μ) (𝓝[>] 0) (𝓝 ((μ:Measure Band).real live)) := by
  refine limit_set μ (isOpen_lt continuous_const continuous_subtype_val).measurableSet
    self_mem_nhdsWithin fun x => ?_
  rcases x.2.1.eq_or_lt with p|p
  · rw [Set.indicator_of_notMem (show x ∉ live from not_lt_of_ge p.ge)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← p,Real.zero_rpow (ne_of_gt (show 0 < t from ht))]
  rw [Set.indicator_of_mem (show x ∈ live from p)]
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0)
    (Real.continuousAt_const_rpow (b:=0) p.ne').tendsto

theorem stationary_edge (μ : FiniteMeasure Band) :
    Tendsto (heat μ) atTop (𝓝 ((μ:Measure Band).real still)) := by
  refine limit_set μ (isClosed_eq continuous_subtype_val continuous_const).measurableSet
    (eventually_gt_atTop 0) fun x => ?_
  rcases x.2.2.eq_or_lt with p|p
  · rw [Set.indicator_of_mem (show x ∈ still from p)]
    simp [p]
  rw [Set.indicator_of_notMem (show x ∉ still from p.ne)]
  exact tendsto_rpow_atTop_of_base_lt_one _ (lt_of_lt_of_le (by norm_num) x.2.1) p

#print axioms positive_edge
#print axioms stationary_edge

end Beam
end YMCS.Torus.WilsonLoop.Time
