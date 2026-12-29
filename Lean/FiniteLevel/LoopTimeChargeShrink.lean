import LoopTimeChargeWeak
/-!
# Bounded rescaling for the compactness obstruction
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

def shrink (x : E) := ((↑(1+‖x‖:ℝ):ℂ)⁻¹) • x

omit [CompleteSpace E] in
lemma shrink_norm (x : E) : ‖shrink x‖ = ‖x‖ / (1 + ‖x‖) := by
  rw [shrink,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div]

omit [CompleteSpace E] in
lemma shrink_bounded (x : E) : shrink x ∈ Metric.closedBall (0:E) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,shrink_norm,div_le_iff₀ (by positivity)]
  linarith

omit [CompleteSpace E] in
lemma shrink_nontrivial (x : E) (h : 1/2 ≤ ‖x‖^2) : 1/3 ≤ ‖shrink x‖ := by
  rw [shrink_norm,le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg x]

omit [CompleteSpace E] in
lemma shrink_inner (x : E) {w : ℕ → E} (h : Tendsto (fun n => ⟪x,w n⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun n => ⟪x,shrink (w n)⟫_ℂ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [shrink,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),inv_mul_eq_div,div_le_iff₀ (by positivity)]
  exact le_mul_of_one_le_right (norm_nonneg _) (by simp)

end Charge

#print axioms Charge.shrink_norm
#print axioms Charge.shrink_bounded
#print axioms Charge.shrink_nontrivial
#print axioms Charge.shrink_inner

end YMCS.Torus.WilsonLoop.Time
