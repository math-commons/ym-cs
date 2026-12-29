import NearPhase
/-!
# A continuous link weight with explicit Haar mass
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

namespace Near
open Matrix LocalDet
open scoped Matrix.Norms.L2Operator

open Vacuum Vacuum.Forest
variable {u D : ℝ}

def taper (u x : ℝ) := max 0 (min 1 (2 - u^2*x))

lemma taper_cont (u : ℝ) : Continuous (taper u) := by unfold taper; fun_prop
lemma taper_lo (u x : ℝ) : 0 ≤ taper u x := le_max_left _ _
lemma taper_hi (u x : ℝ) : taper u x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma taper_support (p : 0 < u) {x : ℝ} (h : taper u x ≠ 0) :
    x ≤ 2 * (u⁻¹)^2 := by
  by_contra! b
  rw [inv_pow,← div_eq_mul_inv,div_lt_iff₀ (by positivity)] at b
  have d : 2-u^2*x ≤ 0 := by linarith
  exact h (max_eq_left ((min_le_right _ _).trans d))

lemma taper_cost (p : Prices 1 D) (h : 1 ≤ u) :
    exp (-D-3*log u) ≤ ∫ g, taper u (defect g) ∂Torus.haar := by
  refine (p.lower u h).trans ?_
  rw [← ball_test]
  have w := weight_ball ((u⁻¹)^2)
  refine integral_mono (unit_int w.measurable w.range)
    (((taper_cont u).comp defect_continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun g => ?_
  simp only [ball]
  split
  next b =>
    refine le_max_of_le_right (le_min le_rfl ?_)
    have v := mul_le_mul_of_nonneg_left b (sq_nonneg u)
    rw [inv_pow,mul_inv_cancel₀ (by have := zero_lt_one.trans_le h; positivity)] at v
    linarith
  · exact taper_lo _ _

def mask (u : ℝ) (U : Field N) := ∏ e, taper u (defect (U e))

lemma mask_cont (u : ℝ) : Continuous (mask (N:=N) u) :=
  continuous_finsetProd _ fun e _ => ((taper_cont u).comp defect_continuous).comp (continuous_apply e)

lemma mask_lo (u : ℝ) (U : Field N) : 0 ≤ mask u U := prod_nonneg fun _ _ => taper_lo _ _

lemma mask_support (p : 0 < u) {U : Field N} (q : mask u U ≠ 0) : Close u U := by
  intro e
  exact taper_support p fun h => q (prod_eq_zero (mem_univ e) h)

lemma places (N : Shape) : (Fintype.card (Place N) : ℝ) = 3 * BulkFree.volume N := by
  simp [Place,Axis,Fintype.card_prod,BulkFree.volume,mul_comm]

theorem mask_cost (N : Shape) (p : Prices 1 D) (h : 1 ≤ u) :
    exp (3 * BulkFree.volume N * (-D-3*log u)) ≤ ∫ U, mask u U ∂prior N := by
  rw [← places, Real.exp_nat_mul]
  unfold mask prior
  rw [integral_fintype_prod_eq_prod (fun _ g => taper u (defect g)),prod_const,card_univ]
  exact pow_le_pow_left₀ (exp_pos _).le (taper_cost p h) _

end Near

end SiteCut

#print axioms SiteCut.Near.taper_cont
#print axioms SiteCut.Near.taper_lo
#print axioms SiteCut.Near.taper_hi
#print axioms SiteCut.Near.taper_support
#print axioms SiteCut.Near.taper_cost
#print axioms SiteCut.Near.mask_cont
#print axioms SiteCut.Near.mask_lo
#print axioms SiteCut.Near.mask_support
#print axioms SiteCut.Near.places
#print axioms SiteCut.Near.mask_cost

end FiveBox
end YMCS.Marked.FiniteLevel
