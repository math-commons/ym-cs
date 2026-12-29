import ResolvedBand
/-!
# Limits for continuous observations when the physical size varies
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}

open Polynomial
variable {f : Field N → ℝ} {d : Field N → ℂ} {P Q : ℂ[X]} {C₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
variable {l : ℕ+} {k : ℤ} {τ F V L B : ℝ}


open YMCS.Torus.Cells Comparison

theorem continuous_probe {T : Field N → ℂ} (r : Continuous T) (n : ℕ) :
    ContinuousOn (fun x => (observed l τ k n x N).normalizedProbe T) (band N V L B) := by
  have y : Continuous (fun x => (observed l τ k n x N).probe T) := by
    simpa only [Laws.probe,Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := prior N)
        (f := fun x U => T U * (observed l τ k n x N).a U)
        ((r.comp continuous_snd).mul (observed_continuous l τ k n N)) isCompact_univ)
  exact y.continuousOn.div (observed_trace_cont l τ k n N).continuousOn
    (fun _ x => norm_pos_iff.mp (observed_mass l τ k n N x.2.1))

theorem moving_probe (g : Canonical.Family l τ k V) (u : 0 < L) (w : 0 < B)
    {T : Field N → ℂ} (r : Continuous T)
    {x : ℕ → ℝ} {n : ℕ → ℕ} (a : F ∈ band N V L B) (b : ∀ m, x m ∈ band N V L B)
    (d : Tendsto x atTop (𝓝 F)) (t : Tendsto n atTop atTop) :
    Tendsto (fun m => (observed l τ k (n m) (x m) N).normalizedProbe T) atTop
      (𝓝 (∫ U, T U * limitValue l τ k N F U ∂prior N)) := by
  obtain ⟨U,_,e⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty r.norm.continuousOn
  have h := uniform g u w r.measurable (fun y => e (Set.mem_univ y))
  have z := h.continuousOn (Eventually.frequently (Eventually.of_forall (continuous_probe r)))
  have v : TendstoUniformlyOn (fun m f => (observed l τ k (n m) f N).normalizedProbe T)
      (fun f => ∫ y, T y * limitValue l τ k N f y ∂prior N) atTop (band N V L B) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    exact fun ε he => t.eventually (Metric.tendstoUniformlyOn_iff.mp h ε he)
  exact v.tendsto_comp (z _ a) (tendsto_inf.mpr ⟨d,tendsto_principal.mpr (Eventually.of_forall b)⟩)

#print axioms continuous_probe
#print axioms moving_probe

end YMCS.Resolved
