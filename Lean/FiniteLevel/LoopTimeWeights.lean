import LoopTimeThreshold
/-!
# Difference and curvature moments kill the static sector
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

open CommonTime
variable [CompleteSpace E]

lemma polynomial (x : E) (n : ℕ) :
    ∫ z : Band, z.val ^ n ∂distribution A x = (⟪x,A.T n x⟫_ℂ).re := by
  simpa only [NNReal.coe_natCast,Real.rpow_natCast] using spectral A x n

lemma decrement (x : E) (n : ℕ) :
    ∫ z : Band, z.val ^ n * (1-z.val) ∂distribution A x = CommonTime.step A x n := by
  have i (m : ℕ) : Integrable (fun z : Band => z.val^m) (distribution A x) :=
    integrable_band (by fun_prop)
  rw [gradient,← polynomial,← polynomial,← integral_sub (i n) (i (n+1))]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

lemma curvature (x : E) (n : ℕ) :
    ∫ z : Band, z.val ^ n * (1-z.val)^2 ∂distribution A x = CommonTime.energy A x n := by
  have i (m : ℕ) : Integrable (fun z : Band => z.val^m * (1-z.val)) (distribution A x) :=
    integrable_band (by fun_prop)
  rw [energy_step,← decrement,← decrement,← integral_sub (i n) (i (n+1))]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

lemma decrement_nonneg (x : E) (n : ℕ) : 0 ≤ CommonTime.step A x n := by
  rw [← decrement]
  exact integral_nonneg fun z =>
    mul_nonneg (pow_nonneg z.property.1 _) (sub_nonneg.mpr z.property.2)

lemma energy_nonneg (x : E) (n : ℕ) : 0 ≤ CommonTime.energy A x n := by
  rw [← curvature]
  exact integral_nonneg fun z => mul_nonneg (pow_nonneg z.property.1 _) (sq_nonneg _)

def Below (ν : Measure Band) (ρ : ℝ) : Prop :=
  ∀ᵐ z : Band ∂ν, z.val ≤ ρ ∨ z.val = 1

lemma cutoff_step (x : E) {ρ : ℝ} (p : 0 ≤ ρ)
    (h : ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, CommonTime.step A x n ≤ C * ρ^n) : Below (distribution A x) ρ := by
  have v : Sparse (distribution A x) (fun z => 1-z.val) ρ := by
    simpa only [Sparse,decrement] using h
  have r := cutoff p (continuous_const.sub continuous_subtype_val)
    (fun z => sub_nonneg.mpr z.property.2) v
  exact r.mono fun _ a => a.imp_right fun k => (sub_eq_zero.mp k).symm

lemma cutoff_energy (x : E) {ρ : ℝ} (p : 0 ≤ ρ)
    (h : ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, CommonTime.energy A x n ≤ C * ρ^n) : Below (distribution A x) ρ := by
  have v : Sparse (distribution A x) (fun z => (1-z.val)^2) ρ := by
    simpa only [Sparse,curvature] using h
  have r := cutoff p ((continuous_const.sub continuous_subtype_val).pow 2)
    (fun _ => sq_nonneg _) v
  exact r.mono fun _ a => a.imp_right fun k => (sub_eq_zero.mp (sq_eq_zero_iff.mp k)).symm

lemma cutoff_rate (x : E) {μ : ℝ} (b : Below (distribution A x) (Real.exp (-μ))) :
    Rate A μ x := by
  intro n
  rw [← curvature,← curvature,← integral_const_mul]
  have i (n : ℕ) : Integrable (fun z : Band => z.val^n * (1-z.val)^2) (distribution A x) :=
    integrable_band (by fun_prop)
  refine integral_mono_ae (i _) ((i _).const_mul _) ?_
  filter_upwards [b] with z a
  rw [pow_succ,pow_one,← mul_assoc]
  rcases a with k|k
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ z.property.1 k _) z.property.1) (sq_nonneg _)
  simp [k]

end Transfer

#print axioms Transfer.polynomial
#print axioms Transfer.decrement
#print axioms Transfer.curvature
#print axioms Transfer.decrement_nonneg
#print axioms Transfer.energy_nonneg
#print axioms Transfer.cutoff_step
#print axioms Transfer.cutoff_energy
#print axioms Transfer.cutoff_rate

end YMCS.Torus.WilsonLoop.Time
