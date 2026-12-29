import LoopTimeChargeLadder
/-!
# Quadratic charge suppression dominates polynomial multiplicity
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

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

lemma linear_cut (k : ℕ) {c : ℝ} (p : 0 < c) :
    ∀ᶠ n : ℕ in atTop, -((n:ℝ)-2*k)^2/16 * c ≤ -((n:ℝ)+1) := by
  filter_upwards [eventually_ge_atTop (4*k+1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (128/c))] with n u v
  have b : 4*(k:ℝ)+1 ≤ n := by exact_mod_cast u
  have g : 128 ≤ (n:ℝ)*c := (div_le_iff₀ p).mp v
  have z : 0 ≤ (n:ℝ) := by positivity
  have y : (n:ℝ)^2 ≤ 4*((n:ℝ)-2*k)^2 := by
    nlinarith [sq_le_sq₀ z (show 0 ≤ 2*((n:ℝ)-2*k) by linarith) |>.mpr (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right y p.le,mul_le_mul_of_nonneg_right g z]

lemma gaussian (k : ℕ) {c : ℝ} (p : 0 < c) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * Real.exp (-((n:ℝ)-2*k)^2/16 * c)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h) (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [linear_cut k p] with n a
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a) (sq_nonneg _)

end Charge

#print axioms Charge.linear_cut
#print axioms Charge.gaussian

end YMCS.Torus.WilsonLoop.Time
