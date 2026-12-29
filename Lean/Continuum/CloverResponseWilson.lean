import CloverResponsePatch
/-! An honest Wilson conditional mean on arbitrary link regions. The normalizing integral is strictly positive. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}

def relax (S : Set (Site N)) (β : ℝ) (f : Field N → ℂ) (U : Field N) :=
  patch S (fun W => density β 0 W*f W) U / patch S (density β 0) U

lemma zero_density (β : ℝ) (U : Field N) : density β 0 U = (Torus.gauge β U : ℂ) := by
  simp [density,determinant]

lemma denominator (S : Set (Site N)) (β : ℝ) (U : Field N) :
    patch S (density β 0) U ≠ 0 := by
  haveI : (prior N).IsOpenPosMeasure := by unfold prior; infer_instance
  have c : Continuous (fun V => Torus.gauge β (refresh S U V)) :=
    (gauge_continuous β).comp ((refresh_cont S).comp (continuous_const.prodMk continuous_id))
  have p : 0 < ∫ V, Torus.gauge β (refresh S U V) ∂prior N :=
    integral_pos_of_integrable_nonneg_nonzero (x:=1) c
      (c.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun _ => (gauge_pos _ _).le) (gauge_pos _ _).ne'
  simp only [patch,zero_density,integral_complex_ofReal]
  exact_mod_cast p.ne'

lemma relax_cont (S : Set (Site N)) (β : ℝ) (b : Continuous f) :
    Continuous (relax S β f) :=
  (patch_cont S (f:=fun U => density β 0 U*f U) ((density_continuous _ _).mul b)).div
    (patch_cont S (density_continuous _ _)) (denominator S β)

theorem relax_fixed (S : Set (Site N)) (β : ℝ) (f : Field N → ℂ) :
    Detached S (relax S β f) := by
  intro U V
  rw [relax,relax,patch_detached _ _ U V,patch_detached _ _ U V]

theorem flatten (S : Set (Site N)) (β : ℝ) (f : Field N → ℂ) (U : Field N) :
    patch S (fun V => density β 0 V * relax S β f V) U =
      patch S (fun V => density β 0 V * f V) U := by
  rw [patch_mul (relax_fixed S β f),relax,mul_div_cancel₀ _ (denominator S β U)]

end YMCS.Marked.Replicas
end
