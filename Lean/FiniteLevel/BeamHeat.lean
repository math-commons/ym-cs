import BeamLaw
/-!
# Continuity and monotonicity of the positive-time spectral integral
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

lemma smooth_kernel (h : 0 ≤ t) : Continuous (fun x : Band => (x:ℝ)^t) :=
  continuous_subtype_val.rpow_const fun _ => .inr h

lemma heat_cont (μ : FiniteMeasure Band) (a : 0 < t) : ContinuousAt (heat μ) t := by
  refine continuousAt_of_dominated (F:=fun s (x : Band) => (x:ℝ)^s)
    (bound:=fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [le_mem_nhds a] with u h
    exact (smooth_kernel h).aestronglyMeasurable
  · filter_upwards [le_mem_nhds a] with u h
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg x.2.1 _)]
    exact Real.rpow_le_one x.2.1 x.2.2 h
  · refine Eventually.of_forall fun x => ?_
    rcases x.2.1.eq_or_lt with h | h
    · have u : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t] fun s => (x:ℝ)^s := by
        filter_upwards [lt_mem_nhds a] with s l
        rw [← h,Real.zero_rpow l.ne']
      exact continuousAt_const.congr_of_eventuallyEq u.symm
    exact Real.continuousAt_const_rpow h.ne'

lemma decreasing (μ : FiniteMeasure Band) (b : 0 < s) (h : s ≤ t) :
    heat μ t ≤ heat μ s := by
  refine integral_mono
    ((smooth_kernel (b.le.trans h)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((smooth_kernel b.le).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro x
  rcases x.2.1.eq_or_lt with a | a
  · simp [← a,Real.zero_rpow b.ne',Real.zero_rpow (b.trans_le h).ne']
  exact Real.rpow_le_rpow_of_exponent_ge a x.2.2 h

#print axioms heat_cont
#print axioms decreasing

end Beam
end YMCS.Torus.WilsonLoop.Time
