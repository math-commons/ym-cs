import LoopStepFrequencyLaw
import Mathlib.MeasureTheory.Integral.Regular
/-!
# A compact spectral cutoff for the real-time winding limit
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

abbrev PhasePlane := ℝ × ℝ

structure Cut where
  ρ : PhasePlane → ℝ
  cont : Continuous ρ
  support : HasCompactSupport ρ
  range : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1

variable (ν : Measure PhasePlane) [IsFiniteMeasure ν]

def Cut.tail (w : Cut) (μ : Measure PhasePlane) :=
  ∫ x, (1 - w.ρ x) ∂μ

theorem carve {ε : ℝ} (e : 0 < ε) :
    ∃ w : Cut, w.tail ν < ε := by
  obtain ⟨K,_,k,m⟩ := MeasurableSet.exists_isCompact_sdiff_lt MeasurableSet.univ
      (measure_ne_top ν _) (ENNReal.ofReal_ne_zero_iff.mpr e)
  obtain ⟨ρ,h,_,s,r⟩ := exists_continuous_one_zero_of_isCompact k isClosed_empty
    (Set.disjoint_empty K)
  refine ⟨⟨ρ,ρ.continuous,s,r⟩,?_⟩
  have u : ENNReal.ofReal (∫ x, (1 - ρ x) ∂ν) ≤ ν (Set.univ \ K) := by
    apply integral_le_measure
    · exact fun x _ => sub_le_self _ (r x).1
    · intro x hx
      have xk : x ∈ K := by simpa using hx
      change 1 - ρ x ≤ 0
      rw [h xk]
      exact sub_nonpos.mpr le_rfl
  exact ENNReal.ofReal_lt_ofReal_iff e |>.mp (u.trans_lt m)

theorem Cut.expression (w : Cut) :
    w.tail ν = ν.real Set.univ - ∫ x, w.ρ x ∂ν := by
  rw [tail,integral_sub (integrable_const _) (w.cont.integrable_of_hasCompactSupport w.support),
    integral_const,smul_eq_mul,mul_one]

theorem Cut.phase (w : Cut) {f : PhasePlane → ℂ} (c : Continuous f)
    (b : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∫ x, f x ∂ν) - ∫ x, (w.ρ x:ℂ) * f x ∂ν‖ ≤ w.tail ν := by
  have v : HasCompactSupport (fun x => (w.ρ x:ℂ) * f x) :=
    (w.support.comp_left (g:=Complex.ofReal) Complex.ofReal_zero).mul_right (f':=f)
  have cv : Continuous (fun x => (w.ρ x:ℂ) * f x) :=
    (Complex.continuous_ofReal.comp w.cont).mul c
  rw [← integral_sub (Integrable.of_bound c.aestronglyMeasurable 1 (Eventually.of_forall b))
    (cv.integrable_of_hasCompactSupport v)]
  refine norm_integral_le_of_norm_le
    ((integrable_const (1:ℝ)).sub (w.cont.integrable_of_hasCompactSupport w.support))
    (Eventually.of_forall fun x => ?_)
  change ‖f x - (w.ρ x:ℂ)*f x‖ ≤ 1 - w.ρ x
  have h := sub_nonneg.mpr (w.range x).2
  rw [← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
  exact mul_le_of_le_one_right h (b x)

end Frequency

end Step

#print axioms Step.Frequency.carve
#print axioms Step.Frequency.Cut.expression
#print axioms Step.Frequency.Cut.phase

end YMCS.Torus.WilsonLoop.Time
