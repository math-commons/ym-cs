import SignedFiveBetaDensity
/-! Differentiation under the integral for any bounded measurable insertion. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

lemma unscaled_slope (a : 0 < β) (k : ℤ) (m₀ : Measurable F) (v : ∀ U, ‖F U‖ ≤ 1) :
    HasDerivAt (fun x => unscaled x k F) (-(unscaled β k (withEnergy F))) β := by
  let H (x : ℝ) (U : Field N) := density x k U * F U
  let H' (x : ℝ) (U : Field N) := -(density x k U * withEnergy F U)
  have y (x : ℝ) (U : Field N) : HasDerivAt (fun y => H y U) (H' x U) x := by
    unfold H H' withEnergy
    simpa only [neg_mul,mul_neg,mul_assoc,mul_left_comm,mul_comm] using
      (density_slope U x k).mul_const (F U)
  have b : Measurable (withEnergy F) :=
    (Complex.continuous_ofReal.measurable.comp energy_continuous.measurable).mul m₀
  have u : Integrable (fun U : Field N => Torus.energy U * ‖determinant k U‖) (prior N) :=
    (energy_continuous.mul (determinant_continuous k).norm).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have g := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=H) (F':=H')
    (lt_mem_nhds a) (.of_forall fun x => (integ x k m₀ v).aestronglyMeasurable) (integ β k m₀ v)
    (((density_continuous β k).measurable.mul b).neg.aestronglyMeasurable)
    (.of_forall fun U _ e => slope_bound e k U (v U)) u (.of_forall fun U x _ => y x U)).2
  simpa only [H',H,integral_neg,unscaled] using g

end YMCS.Marked.Shell.LocalPhase
end
