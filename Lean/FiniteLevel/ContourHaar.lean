import ContourFlux
/-!
# The compactly supported flux integrates to zero on each real fiber
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour.Shift.Density

open MeasureTheory Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {p : Shift E F} (f : p.Density)


lemma slice {g : ℝ → E → ℂ} (h : ContinuousOn (fun a : ℝ × E => g a.1 a.2) p.box)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) : ContinuousOn (g s) p.K :=
  h.comp (f := fun w => (s,w)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hw => ⟨hs,hw⟩)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [FiniteDimensional ℝ E] in
lemma directional_int {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) (d : E) :
    IntegrableOn (fun w => f.directional s w d) p.K μ :=
  (slice (p := p) (g := fun r w => f.directional r w d) (f.cd d) hs).integrableOn_compact p.compact

lemma directional_zero {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) (d : E) :
    (∫ w in p.K, f.directional s w d ∂μ) = 0 := by
  have aux : ContinuousOn (f.flux s) p.K :=
    p.contχ.continuousOn.smul
      (slice (p := p) (g := fun r w => f.f (p.motion r w)) f.cf hs)
  have int := (aux.integrableOn_compact (μ := μ) p.compact).integrable_of_forall_notMem_eq_zero
    (fun w hw => by simp [flux, p.vanish w hw])
  have zero (w : E) (hw : w ∉ p.K) : f.directional s w d = 0 := by
    simp [directional,p.vanish w hw,p.off w hw]
  have prime := (f.directional_int μ hs d).integrable_of_forall_notMem_eq_zero zero
  have eq := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := μ) (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun _ => 1) (f' := fun _ => 0)
    (g := f.flux s) (g' := fun w => f.directional s w d) (v := d)
    (by simp) (by simpa using prime) (by simpa using int)
    (fun x _ => by simpa using (hasFDerivAt_const (1 : ℂ) x (𝕜 := ℝ)).hasLineDerivAt d)
    (fun x _ => f.line s hs x d)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  simpa using eq

theorem stationary_integral {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) :
    (∫ w in p.K, f.velocity s w ∂μ) = 0 := by
  simp only [velocity]
  rw [integral_add (f.directional_int μ hs p.u)
        ((f.directional_int μ hs p.v).const_mul Complex.I),
      integral_const_mul,f.directional_zero μ hs,f.directional_zero μ hs,mul_zero,add_zero]

#print axioms directional_zero
#print axioms stationary_integral

end YMCS.Contour.Shift.Density
