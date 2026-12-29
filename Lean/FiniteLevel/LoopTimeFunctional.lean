import LoopTimeShort
import MirrorMoments
import Mathlib.Analysis.Complex.AbsMax
/-!
# Signed expectations as bounded functionals and an analytic phase extraction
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

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

def cost (N : Shape) (β : ℝ) (k : ℤ) :=
  (∫ U, ‖density β k U‖ ∂prior N) / ‖Z N β k‖

lemma norm_bound (β : ℝ) (k : ℤ) (L : List (Layer N 2)) (q : Weight N) :
    ‖mean β k (data L*q)‖ ≤ cost N β k * ‖q‖ := by
  change ‖expectation β k (fun U => Layer.eval L U * q U)‖ ≤ _
  rw [expectation,norm_div,cost,div_mul_eq_mul_div,← integral_mul_const]
  refine div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_)
    (norm_nonneg _)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (((density_continuous β k).norm.mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (ae_of_all _ fun U => ?_)
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _)
    (Layer.norm_le _ _)).trans (q.norm_coe_le_norm _)) (norm_nonneg _)

def pairing (β : ℝ) (k : ℤ) (L : List (Layer N 2)) : Weight N →L[ℂ] ℂ :=
  ((mean β k).comp (LinearMap.mulLeft ℂ (data L))).mkContinuous (cost N β k)
    (norm_bound β k L)

lemma pairing_apply (β : ℝ) (k : ℤ) (L : List (Layer N 2)) (q : Weight N) :
    pairing β k L q = expectation β k (fun U => Layer.eval L U * q U) := rfl

lemma disk {f : ℂ → ℂ} (a : Differentiable ℂ f) {B : ℝ} (b : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ B) :
    ‖f 0‖ ≤ B := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x:=(0:ℂ)) (r:=1)) a.diffContOnCl ?_
    (subset_closure (Metric.mem_ball_self zero_lt_one))
  intro z h
  rw [frontier_ball _ one_ne_zero,Metric.mem_sphere,dist_zero_right] at h
  exact b z h

def bead (u z : ℂ) := u + 2*z + z^2 * conj u

def radiusFactor (u z : ℂ) := 2 + 2 * (conj z*u).re

lemma bead_factor (u : ℂ) {z : ℂ} (h : ‖z‖ = 1) :
    bead u z = z * (radiusFactor u z:ℂ) := by
  have e : z * conj z = 1 := by rw [Complex.mul_conj',h]; simp
  rw [bead,radiusFactor,Complex.ofReal_add,Complex.ofReal_ofNat,← Complex.add_conj,
    map_mul,starRingEnd_apply,starRingEnd_apply,starRingEnd_apply,star_star]
  rw [starRingEnd_apply] at e
  linear_combination -u * e

lemma factor_bound {u z : ℂ} (a : ‖u‖ = 1) (b : ‖z‖ = 1) :
    0 ≤ radiusFactor u z ∧ radiusFactor u z ≤ 4 := by
  have e := Complex.abs_re_le_norm (conj z*u)
  rw [norm_mul,Complex.norm_conj,a,b,one_mul] at e
  unfold radiusFactor
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2]

end Ribbon

#print axioms Ribbon.norm_bound
#print axioms Ribbon.pairing_apply
#print axioms Ribbon.disk
#print axioms Ribbon.bead_factor
#print axioms Ribbon.factor_bound

end YMCS.Torus.WilsonLoop.Time
