import WSignedDifference
/-! Product-circle waves determine every continuous matrix coefficient. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace SpectralOrder
variable (H : C(Area,ℂ))

lemma product_integrable (P : C(Area,ℂ)) : Integrable (fun x => P x * H x) areaLaw :=
  (P.continuous.mul H.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (van : ∀ m : Index, (∫ x, wave m x * H x ∂areaLaw) = 0)
include van

lemma against_polynomial (P : C(Area,ℂ)) (p : P ∈ polynomials) :
    (∫ x, P x * H x ∂areaLaw) = 0 := by
  induction p using Submodule.span_induction with
  | mem x f =>
    obtain ⟨m,rfl⟩ := f
    exact van m
  | zero => simp
  | add P Q _ _ e f =>
    simp only [ContinuousMap.add_apply,add_mul,integral_add (product_integrable H P)
      (product_integrable H Q),e,f,add_zero]
  | smul a P _ e =>
    simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,e,mul_zero]

lemma against_continuous (F : C(Area,ℂ)) :
    (∫ x, F x * H x ∂areaLaw) = 0 := by
  apply norm_le_zero_iff.mp
  refine le_of_forall_pos_le_add (fun ε e => ?_)
  obtain ⟨P,p,g⟩ := Momentum.approximate F (show 0 < ε/(‖H‖+1) by positivity)
  rw [zero_add,← sub_zero (∫ x, F x * H x ∂areaLaw),← against_polynomial H van P p,
    ← integral_sub (product_integrable H F) (product_integrable H P)]
  have u (x : Area) : ‖F x * H x - P x * H x‖ ≤ ε := by
    rw [← sub_mul,norm_mul]
    exact (mul_le_mul (g x) ((H.norm_coe_le_norm x).trans (by linarith)) (norm_nonneg _)
      (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  simpa using norm_integral_le_of_norm_le_const (μ:=areaLaw) (Eventually.of_forall u)

theorem waves_determine : H = 0 := by
  have a := against_continuous H van (star H)
  have b : (∫ x, ‖H x‖^2 ∂areaLaw) = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_zero,← a]
    apply integral_congr_ae
    filter_upwards with x
    simp [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  have v : Continuous (fun x => ‖H x‖^2) := H.continuous.norm.pow 2
  have d := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (v.integrable_of_hasCompactSupport (μ:=areaLaw) (HasCompactSupport.of_compactSpace _))).mp b
  have r := Measure.eq_of_ae_eq d v continuous_const
  ext x
  simpa using congrFun r x

#print axioms waves_determine
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
