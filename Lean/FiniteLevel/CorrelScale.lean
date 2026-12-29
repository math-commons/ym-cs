import SourceMoments
/-!
# Bounded physical periods imply the required logarithmic size estimate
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

namespace MomentCap
open LocalDet Near Vacuum.Forest

variable {R : ℝ}

lemma high_beta {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 0)) (p : ∀ i, 0 < a i) :
    Tendsto (fun i => beta 1 (a i)) atTop atTop := by
  have t : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall p⟩
  simpa only [beta,mul_one,div_eq_mul_inv,Pi.inv_apply] using
    t.inv_tendsto_nhdsGT_zero.const_mul_atTop (by norm_num : (0:ℝ) < 4)

lemma reference_limit {G : ℕ → Mesh R} (a : Tendsto (fun j => (G j).a) atTop (𝓝 0)) :
    Tendsto (fun j => (G j).a * ((G j).ref.val:ℝ)) atTop (𝓝 R) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (show Tendsto (fun j => (G j).a / 2) atTop (𝓝 0) by simpa using a.div_const 2)
  rw [Real.dist_eq]
  exact (G i).nearest

lemma volume_physical (N : Shape) {a : ℝ} (u : 0 < a) :
    BulkFree.volume N =
      ((∏ i, a * ((N i).val:ℝ))/4^3) * (beta 1 a)^3 := by
  unfold BulkFree.volume Torus.Site
  simp only [Fintype.card_pi,ZMod.card,Axis,Fin.prod_univ_three,Nat.cast_mul,beta,mul_one]
  field_simp

lemma bounded_volume {W : ℕ → Shape} {a : ℕ → ℝ}
    (b : Tendsto a atTop (𝓝 0)) (u : ∀ j, 0 < a j) (d : ∀ᶠ j in atTop, EvenBox (W j))
    {L : Period} (p : Tendsto (fun j i => a j * (((W j) i).val:ℝ)) atTop (𝓝 L)) :
    Refinement W (fun j => beta 1 (a j)) := by
  have h := (tendsto_finsetProd (s:=univ) (fun i _ => tendsto_pi_nhds.mp p i)).div_const
    ((4:ℝ)^3)
  let C := |(∏ i, L i)/4^3| + 1
  have c : 0 < C := by unfold C; positivity
  have f : (∏ i, L i)/4^3 < C := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨d,high_beta b u,log C,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds f)] with j g
  have e := u j
  have v : 0 < beta 1 (a j) := by unfold beta; positivity
  have w := zero_lt_one.trans_le (volume_ge (W j))
  have y : BulkFree.volume (W j) ≤ C * (beta 1 (a j))^3 := by
    rw [volume_physical _ e]
    exact mul_le_mul_of_nonneg_right g.le (by positivity)
  refine (Real.log_le_log w y).trans_eq ?_
  rw [Real.log_mul c.ne' (by positivity),Real.log_pow]
  norm_num

end MomentCap

end SiteCut

#print axioms SiteCut.MomentCap.high_beta
#print axioms SiteCut.MomentCap.reference_limit
#print axioms SiteCut.MomentCap.volume_physical
#print axioms SiteCut.MomentCap.bounded_volume

end FiveBox
end YMCS.Marked.FiniteLevel
