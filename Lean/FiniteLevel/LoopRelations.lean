import LoopCyclic
/-!
# Exact loop relations pass to the limiting law and its multiplication operators
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut

variable {W : ℕ → Shape} {β : ℕ → ℝ} {l : ℕ}
variable {C : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}


lemma Converges.relation (t : Converges β l C φ P) {f : TraceBox → ℂ}
    (c : Continuous f)
    (a : ∀ᶠ j in atTop, ∀ U, f (profile (C j) U) = 0) :
    ∀ᵐ v ∂(P : Measure TraceBox), f v = 0 := by
  have k := t.2 (fun v => (‖f v‖:ℂ)) (Complex.continuous_ofReal.comp c.norm)
  have zero : Tendsto (fun j => expectation (β (φ j)) l
      (fun U => (‖f (profile (C (φ j)) U)‖:ℂ))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [t.1.tendsto_atTop.eventually a] with j h
    simp [h,expectation]
  have b := tendsto_nhds_unique k zero
  rw [integral_complex_ofReal,Complex.ofReal_eq_zero] at b
  have h := (integral_eq_zero_iff_of_nonneg (f:=fun v => ‖f v‖) (fun _ => norm_nonneg _)
    (c.norm.integrable_of_hasCompactSupport (.of_compactSpace _))).mp b
  exact h.mono fun _ u => norm_eq_zero.mp u

lemma Converges.identify (t : Converges β l C φ P) {i j : ℕ}
    (a : ∀ᶠ k in atTop, ∀ U, (C k i).value U = (C k j).value U) :
    Joint.operator P i = Joint.operator P j := by
  have r := t.relation (f:=fun v => observe i v - observe j v)
    ((observe_cont i).sub (observe_cont j))
    (a.mono fun k h U => by rw [observe_value,observe_value,sub_eq_zero,h])
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [r,Joint.apply_ae P i f,Joint.apply_ae P j f] with v h u w
  rw [u,w,sub_eq_zero.mp h]

lemma Converges.reversed (t : Converges β l C φ P) {i j : ℕ}
    (a : ∀ᶠ k in atTop, (C k i).toContour = (C k j).reverse) :
    Joint.operator P i = Joint.operator P j :=
  t.identify (a.mono fun k h U => by rw [h,Contour.reversed])

#print axioms Converges.relation
#print axioms Converges.identify
#print axioms Converges.reversed

end YMCS.Torus.WilsonLoop
