import LoopTimeAuxCCContact
/-!
# Uniform finite-mesh control of every shorter date from one longer date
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Beam
open scoped Polynomial BoundedContinuousFunction

variable {μ ν : FiniteMeasure Band}

lemma band_monotone (μ : FiniteMeasure Band) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    heat μ v ≤ heat μ u := by
  rcases hu.eq_or_lt with rfl|h₀
  · rw [mass_zero] 
    have m := integral_mono (kernel_int μ h)
      (integrable_const (μ:=(μ:Measure Band)) (1:ℝ)) (fun x => Real.rpow_le_one x.2.1 x.2.2 h)
    simpa [heat] using m
  exact decreasing μ h₀ h

lemma window_bound (C : Channel n) {a : ℝ} (b : 0 < a) (w : 0 < a*n)
    (j l : T n) (h : a*j.val ≤ a*l.val) :
    |C.arc j - C.arc 0| ≤ max (C.arc 0 - C.arc l) 0 + 12*(a*l.val)/(a*n) := by
  obtain ⟨ν, f⟩ := C.arc_law b
  have g (t : T n) := f.rate (C.arc_upper _) b w t
  have m := band_monotone ν (by positivity) h
  have u := band_monotone ν (le_refl 0) (show 0 ≤ a*j.val by positivity)
  have q := sub_nonneg.mp (f.lower j)
  have e := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤12)) w.le
  rw [f.mass] at u
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith [g l,le_max_left (C.arc 0-C.arc l) 0]
  linarith [g j,le_max_right (C.arc 0-C.arc l) 0]

end Aux
end Charge

#print axioms Charge.Aux.band_monotone
#print axioms Charge.Aux.window_bound

end YMCS.Torus.WilsonLoop.Time
