import LevelZeroLog
/-!
# Nonvanishing of a tilted integral also certifies analytic dependence
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
namespace ZeroFree
open Metric
variable {R B D a c : ℝ} {F T : ℂ → ℂ} {z w : ℂ}
open ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g φ : X → ℝ}
lemma tilt_mgf (hw : AEMeasurable g μ) (nn : ∀ x, 0 ≤ g x) (φ : X → ℝ) :
    Contour.tilt μ g φ = complexMGF φ (μ.withDensity (fun x => ENNReal.ofReal (g x))) := by
  funext z
  rw [complexMGF,integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (nn x),Complex.real_smul])

theorem tilt_diff (hw : AEMeasurable g μ) (nn : ∀ x, 0 ≤ g x) (hm : AEMeasurable φ μ)
    (nz : ∀ z ∈ ball (0:ℂ) R, Contour.tilt μ g φ z ≠ 0) :
    DifferentiableOn ℂ (Contour.tilt μ g φ) (ball 0 R) := by
  rw [tilt_mgf hw nn] at nz ⊢
  apply differentiableOn_complexMGF.mono
  intro z hz
  have sub : Set.Ioo (-R) R ⊆ integrableExpSet φ (μ.withDensity (fun x => ENNReal.ofReal (g x))) := by
    intro s hs
    have h₁ : (s:ℂ) ∈ ball (0:ℂ) R := by
      simpa only [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt] using
        (show -R < s ∧ s < R from hs)
    by_contra bad
    exact nz s h₁ (complexMGF_undef
      (hm.mono_ac (withDensity_absolutelyContinuous μ _)) (by simpa [integrableExpSet] using bad))
  have h : |z.re| < R := (Complex.abs_re_le_norm _).trans_lt
    (by simpa only [mem_ball,dist_zero_right] using hz)
  exact interior_maximal sub isOpen_Ioo (abs_lt.mp h)

#print axioms tilt_diff

end ZeroFree

end YMCS.Level.PureGuard
