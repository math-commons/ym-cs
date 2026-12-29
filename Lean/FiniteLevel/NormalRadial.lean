import NormalCauchy
/-!
# Expanding a multivariate analytic density on scalar lines without dimension loss
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory Metric
variable {ι : Type*} [Fintype ι]
variable {j : ℕ}

variable {L M : ℝ} {f : (ι → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (ι → ℂ) ℂ}

namespace Disk
variable (h : Disk f L M)
include h


lemma radial (hp : HasFPowerSeriesAt f p 0) {v : ι → ℂ} (a : ‖v‖ ≤ 2*L)
    (n : ℕ) : ‖p n (fun _ => v)‖ ≤ M := by
  obtain ⟨d,c,eq⟩ := h.line a hp
  have t := circle_cost d c n
  rw [← eq,FormalMultilinearSeries.compContinuousLinearMap_apply] at t
  simpa [Function.comp_def] using t

lemma value (hp : HasFPowerSeriesAt f p 0) {v : ι → ℂ} (a : ‖v‖ ≤ L) :
    HasSum (fun j => p j (fun _ => v)) (f v) := by
  have q : ‖(2:ℂ) • v‖ ≤ 2*L := by
    rw [norm_smul,Complex.norm_ofNat]
    linarith
  obtain ⟨d,_,e⟩ := h.line q hp
  have g := d.hasFPowerSeriesOnBall (R := 1) (by norm_num)
  have t := g.hasSum (y := (2:ℂ)⁻¹) (by
    rw [eball_coe,mem_ball,dist_zero_right,norm_inv,Complex.norm_ofNat]
    norm_num)
  rw [NNReal.coe_one,← e] at t
  simp only [FormalMultilinearSeries.compContinuousLinearMap_apply] at t
  simpa [Function.comp_def,smul_smul] using t

lemma coefficient (hp : HasFPowerSeriesAt f p 0) (n : ℕ) (y : ι → ℂ) :
    ‖p n (fun _ => y)‖ ≤ M*(1/2)^n*(‖y‖/L)^n := by
  let r := (1/2:ℝ)*(‖y‖/L)
  let v := (r:ℂ)⁻¹ • y
  have l := h.pos
  have nn : 0 ≤ r := by unfold r; positivity
  have eq : (r:ℂ) • v = y ∧ ‖v‖ ≤ 2*L := by
    by_cases k : y = 0
    · simp [v,k,l.le]
    have pr : 0 < r := by unfold r; positivity
    refine ⟨smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr pr.ne') _,?_⟩
    rw [show v = (r:ℂ)⁻¹ • y from rfl, norm_smul,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos pr,inv_mul_le_iff₀ pr]
    unfold r
    apply le_of_eq
    field_simp
  have a : p n (fun _ => y) = (r:ℂ)^n * p n (fun _ => v) := by
    conv_lhs => rw [← eq.1]
    simpa using! (p n).toMultilinearMap.map_smul_univ
      (fun _ => (r:ℂ)) (fun _ => v)
  rw [a,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
  refine (mul_le_mul_of_nonneg_left (h.radial hp eq.2 n) (pow_nonneg nn n)).trans_eq ?_
  unfold r
  rw [mul_pow]
  ring

end Disk

#print axioms Disk.radial
#print axioms Disk.value
#print axioms Disk.coefficient

end YMCS.Normal
