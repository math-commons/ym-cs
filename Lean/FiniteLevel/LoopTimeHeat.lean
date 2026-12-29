import LoopTimeRayleigh
/-!
# The strong heat equation and its tilted norm derivative
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

variable [CompleteSpace E] {x y : support A}

lemma shift_integral (h : energyGraph (reduced A) x y) (r : ℝ) (p : 0 < r) :
    (reduced A).T r.toNNReal x = x - primitive A (y:E) r := by
  have b := domain_shift A h r.toNNReal
  rw [average,Real.coe_toNNReal _ p.le,smul_inv_smul₀ p.ne'] at b
  rw [← b,sub_sub_cancel]

theorem heat_equation (h : energyGraph (reduced A) x y) {t : ℝ} (p : 0 < t) :
    HasDerivAt (fun r : ℝ => (reduced A).T r.toNNReal x)
      (-(reduced A).T t.toNNReal y) t := by
  have d := (primitive_derivative A y t).const_sub x
  rw [traceOrbit,project_self] at d
  exact d.congr_of_eventuallyEq ((eventually_gt_nhds p).mono fun r q => shift_integral A h r q)

lemma norm_derivative (h : energyGraph (reduced A) x y) {t : ℝ} (p : 0 < t) :
    HasDerivAt (fun r : ℝ => ‖(reduced A).T r.toNNReal x‖^2)
      (-(2 * (⟪(reduced A).T t.toNNReal x,(reduced A).T t.toNNReal y⟫_ℂ).re)) t := by
  letI := InnerProductSpace.rclikeToReal ℂ (support A)
  have d := (heat_equation A h p).norm_sq
  rw [real_inner_eq_re_inner ℂ,inner_neg_right,map_neg,mul_neg] at d
  exact d

lemma profile_derivative (μ : ℝ) (h : energyGraph (reduced A) x y) {t : ℝ} (p : 0 < t) :
    HasDerivAt (profile (reduced A) μ x)
      (2 * Real.exp (2*t*μ) * (μ * ‖(reduced A).T t.toNNReal x‖^2 -
        (⟪(reduced A).T t.toNNReal x,(reduced A).T t.toNNReal y⟫_ℂ).re)) t := by
  have e := (((hasDerivAt_id' t).const_mul (2:ℝ)).mul_const μ).exp
  convert e.mul (norm_derivative A h p) using 1 <;> first | rfl | ring

def Rayleigh (μ : ℝ) (u v : E) (t : ℝ≥0) : Prop :=
  μ * ‖A.T t u‖^2 ≤ (⟪A.T t u,A.T t v⟫_ℂ).re

lemma derivative_iff (μ : ℝ) (h : energyGraph (reduced A) x y) {t : ℝ≥0} (p : 0 < t) :
    deriv (profile (reduced A) μ x) t ≤ 0 ↔ Rayleigh (reduced A) μ x y t := by
  have fact {a b : ℝ} (e : 0 < a) : a*b ≤ 0 ↔ b ≤ 0 := by
    simpa only [mul_zero] using (show a*b ≤ a*0 ↔ b ≤ 0 from mul_le_mul_iff_right₀ e)
  rw [(profile_derivative A μ h (NNReal.coe_pos.mpr p)).deriv,Real.toNNReal_coe,
    fact (by positivity),sub_nonpos]
  rfl

end Transfer

#print axioms Transfer.shift_integral
#print axioms Transfer.heat_equation
#print axioms Transfer.norm_derivative
#print axioms Transfer.profile_derivative
#print axioms Transfer.derivative_iff

end YMCS.Torus.WilsonLoop.Time
