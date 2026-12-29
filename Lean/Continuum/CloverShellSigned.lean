import CloverShellTight
/-! Keep one power of the actual observable under each positive comparison law before estimating signed variation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}

def variationOf (β : ℝ) (k : ℤ) (F : Field N → ℝ) :=
  (∫ U, ‖density β k U‖ * F U ∂prior N) / ‖Z N β k‖

lemma avg_eq (w F : Field N → ℝ) :
    avg w F = (∫ U, w U * F U ∂prior N) / mass N w := by
  simp only [avg,div_mul_eq_mul_div,integral_div]

lemma signed_square (β : ℝ) (k : ℤ) {F : Field N → ℝ} (b : Continuous F) (p : ∀ U, 0 ≤ F U) :
    (∫ U, ‖density β k U‖ * F U ∂prior N)^2 ≤
    (∫ U, Torus.gauge β U * F U ∂prior N) * (∫ U, paired β k U * F U ∂prior N) := by
  have i : Integrable (fun U => Torus.gauge β U * F U) (prior N) :=
    int_real ((gauge_continuous β).mul b)
  have j : Integrable (fun U => paired β k U * F U) (prior N) :=
    int_real ((paired_cont β k).mul b)
  have l : Integrable (fun U => ‖density β k U‖ * F U) (prior N) :=
    int_real ((density_continuous β k).norm.mul b)
  refine Torus.quadratic (integral_nonneg fun U => mul_nonneg (gauge_pos _ U).le (p U))
    (integral_nonneg fun U => mul_nonneg (norm_nonneg _) (p U)) ?_
  intro r
  rw [← integral_const_mul,← integral_const_mul,← integral_add (i.const_mul _) j]
  refine integral_mono (l.const_mul _) ((i.const_mul _).add j) fun U => ?_
  simp only [density,norm_mul,Complex.norm_real,Real.norm_of_nonneg (gauge_pos β U).le,paired]
  linarith only [mul_nonneg (mul_nonneg (gauge_pos β U).le (p U))
    (sq_nonneg (r - ‖determinant k U‖))]

theorem signed_avg (g : 0 ≤ β) (k : ℤ) {F : Field N → ℝ}
    (b : Continuous F) (p : ∀ U, 0 ≤ F U) :
    variationOf β k F ^ 2 ≤ ratio N β k ^ 2 * (avg (Torus.gauge β) F * avg (paired β k) F) := by
  obtain ⟨l,m⟩ := both_positive g k N
  rw [variationOf,div_pow,ratio,majorant,div_pow,Real.sq_sqrt (mul_pos l m).le,avg_eq,avg_eq]
  refine (div_le_div_of_nonneg_right (signed_square β k b p) (sq_nonneg _)).trans_eq ?_
  have e := zpos g k N
  field_simp

end YMCS.Marked.Shell
end
