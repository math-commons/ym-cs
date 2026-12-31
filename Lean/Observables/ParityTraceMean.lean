import ParityEarlyCov
import ParitySignProduct
/-!
# A dimension-independent mean bound by testing against the Gaussian norm
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
namespace Signs
variable {ι : Type} [Fintype ι]
open YMCS.Triple Torus Torus.Vacuum Torus.Vacuum.Slice
local notation "Noise" => PiLp 2 (fun _ : ι => Colour.Triple)
open YMCS.Conditioned
variable {f g h : (ι → Colour.Triple) → ℝ} {B C R : ℝ}
open Integrates
local notation "law" => full ι Colour.Triple

lemma norm_phase (x : Noise) :
    phase (fun i j => if i = j then 1 else 0) x =
      Wick.Q (ContinuousLinearMap.id ℝ Noise) x := by
  rw [Wick.Q,ContinuousLinearMap.id_apply,PiLp.inner_apply,phase]
  refine sum_congr rfl fun i _ => ?_
  rw [Torus.WilsonLoop.Marked.Ball.unpack]
  simp

lemma Test.integrable (d : Test f B) : Integrable f law :=
  full_integrable d.quad.1

local instance traceMeasure : MeasurableSpace Noise := borel _
local instance traceBorel : BorelSpace Noise := ⟨rfl⟩

theorem Test.mean (d : Test f B) (b : 0 ≤ B) : |∫ x, f x ∂law| ≤ 6*B := by
  let A := ContinuousLinearMap.id ℝ Noise
  have u := d.small b
  have r : ∀ i : ι, ∑ j, |if i = j then (1:ℝ) else 0| ≤ 1 := by
    intro i
    simp [apply_ite abs]
  have h := covariance_bound (K:=fun i j => if i = j then 1 else 0)
    zero_lt_one r d.quad.1 d.quad.2 (fun z => d.bound z.ofLp) b
  have c : Wick.shift A (pull f) = fun x => 2 * pull f x := by
    funext x
    rw [Wick.shift,d.quad.2.derivative d.quad.1]
    change crossTerm _ x x = _
    rw [d.quad.2.diagonal,u.origin,sub_zero]
  erw [funext norm_phase,Wick.cov_shift A d.quad.1,c,integral_const_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),full_eval_borel (pull f)] at h
  change 2 * |∫ x, f x ∂law| ≤ _ at h
  linarith

#print axioms norm_phase
#print axioms Test.integrable
#print axioms Test.mean
end Signs
end YMCS.Curvature.Block.Matching
end
