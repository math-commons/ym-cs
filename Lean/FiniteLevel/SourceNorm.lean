import SourceCap
/-!
# Testing continuous weights against all products of bounded complex link functions
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

def Probes (W : Field N → ℂ) (b : ℝ) :=
  Continuous W ∧ 0 ≤ b ∧ ∀ F : Sources N, ‖∫ U, W U * F.eval U ∂prior N‖ ≤ b

def Cost (P : Field N → ℂ) (c : ℝ) :=
  ∀ (W : Field N → ℂ) (b : ℝ), Probes W b → Probes (fun U => W U * P U) (b*c)

def unitSources (N : Shape) : Sources N :=
  ⟨fun _ _ => 1,fun _ => continuous_const,fun _ _ => by simp⟩

lemma Probes.read {W : Field N → ℂ} {b : ℝ} (p : Probes W b) :
    ‖∫ U, W U ∂prior N‖ ≤ b := by
  simpa [Sources.eval,unitSources] using p.2.2 (unitSources N)

lemma Probes.int {W : Field N → ℂ} {b : ℝ} (p : Probes W b) (F : Sources N) :
    Integrable (fun U => W U * F.eval U) (prior N) :=
  (p.1.mul F.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma source_trivial (β : ℝ) (k : ℤ) (t : Pattern N) :
    score β k true (fun _ => 1) t = ‖Z N β k‖ := by
  unfold score amplitude Z
  apply congrArg norm
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp [weighted,product,atMark,density,mul_comm]

theorem probe_density (d : EvenBox N) (β : ℝ) (k : ℤ) :
    Probes (N:=N) (density β k) ‖Z N β k‖ := by
  refine ⟨density_continuous _ _,norm_nonneg _,fun F => ?_⟩
  obtain ⟨t,r⟩ := eliminate d β k F (a:=fun _ => 1) continuous_const (fun _ => zero_le_one)
    (indicator ∅) (initial N)
  rw [source_read,source_trivial] at r
  simpa [sourceTerm] using r

def errWeight (β : ℝ) (k : ℤ) (r : ℝ) (U : Field N) :=
  density β k U * ((admitted r U : ℂ) - 1)

lemma err_cont (β : ℝ) (k : ℤ) {r : ℝ} (u : 0 < r) :
    Continuous (errWeight (N:=N) β k r) := by
  have h : Continuous (admitted (N:=N) r) := continuous_finsetProd _ fun e _ =>
    continuous_const.sub ((ramp_bad u).cont.comp (mark_cont _ e))
  exact (density_continuous β k).mul ((Complex.continuous_ofReal.comp h).sub continuous_const)

lemma error_eq (β : ℝ) (k : ℤ) {r : ℝ} (u : 0 < r) {P : Field N → ℂ} (h : Continuous P) :
    (∫ U, errWeight β k r U * P U ∂prior N) = filtered β k (ramp r) P - test β k P := by
  have z := (density_continuous β k).mul h
  have f : Continuous (admitted (N:=N) r) := continuous_finsetProd _ fun e _ =>
    continuous_const.sub ((ramp_bad u).cont.comp (mark_cont _ e))
  have a := (z.mul (Complex.continuous_ofReal.comp f)).integrable_of_hasCompactSupport
    (μ:=prior N) (.of_compactSpace _)
  have e := z.integrable_of_hasCompactSupport (μ:=prior N) (.of_compactSpace _)
  refine Eq.trans ?_ (integral_sub a e)
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [errWeight,admitted]
  ring

end SiteCut

#print axioms SiteCut.Probes.read
#print axioms SiteCut.Probes.int
#print axioms SiteCut.source_trivial
#print axioms SiteCut.probe_density
#print axioms SiteCut.err_cont
#print axioms SiteCut.error_eq

end FiveBox
end YMCS.Marked.FiniteLevel
