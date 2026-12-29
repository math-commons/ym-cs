import WardParts

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

variable {Y J X Z : Type*} [PseudoMetricSpace Y] [Finite Y] (p : J → Y)
    [PseudoMetricSpace Z] [Finite Z] (b : X → Z) (x : Z) (f : Z → Y)
    {r μ : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ μ) (F : Series X)
    (A g : X → Series J) {K t : ℝ}

variable [Fintype X] (H : Data p b x f hr A g μ K t) {d : ℕ} (law : Laws F A g d)
include H hm law

omit [Fintype X] in
theorem after (m : X →₀ ℕ) :
    cost (w p hr {f x}) (block F A m - correction F A g d m) ≤
      factor d K t * mass b x F μ m := by
  have hd := law.shape
  have ht := H.small
  have hk := H.big
  by_cases small : (slots m).card < 2
  · have e (T : X → Series J) : block F T m = 0 := by
      rw [block,law.start m small,atom,AddMonoidAlgebra.single_zero,UniformSpace.Completion.coe_zero,
        zero_mul]
    simp only [correction,homogeneous,e,ite_self,sub_zero,add_zero,zeroCost]
    unfold mass factor
    positivity
  by_cases big : d ≤ (slots m).card
  · have h : (slots m).card ≠ d-1 := by omega
    have h2 : (slots m).card ≠ 2 := by omega
    simp only [correction,homogeneous,if_neg h,if_neg h2,sub_zero,ite_self,add_zero]
    exact high p b x f hr hm F A g H m (by omega) big
  by_cases close : (slots m).card = d-1
  · have e : correction F A g d m = block F g m := by
      by_cases h : d = 4
      · have e2 : (slots m).card ≠ 2 := by omega
        simp only [correction,homogeneous,if_pos close,if_neg e2,sub_zero,ite_self,add_zero]
      · simp only [correction,homogeneous,if_pos close,if_neg h,add_zero]
    rw [e]
    have h := subtract p b x f hr hm F A g H m (by omega)
    rw [show (slots m).card+1 = d by omega] at h
    exact h
  have hd' : d = 4 := by omega
  have hn : (slots m).card = 2 := by omega
  rw [hd']
  simp only [correction,homogeneous,hn,if_true,show (2:ℕ) ≠ 4-1 by decide,if_false,
    zero_add,sub_sub_cancel]
  exact pair p b x f hr hm F A g H m hn

/-- Full coefficient cost, at the incoming radius. Use d=3 on a
pure-gauge remainder and d=4 for a centered invariant scalar. -/
theorem transport :
    cost (w p hr {f x}) (subst F A) ≤ factor d K t * cost (w b hm {x}) F := by
  have h (i) : ‖A i‖ ≤ 1 :=
    (boundNorm _ _).trans ((H.angle i).trans (min_le_left _ _))
  have e := ((exists_action A h F).1.hasSum).sub (cancel F A g law)
  rw [sub_zero] at e
  have ht := H.small
  have hk := H.big
  have a : HasSum (mass b x F μ) (cost (w b hm {x}) F) :=
    (converges (w b hm {x}) F).hasSum
  refine sumLimit _ e (a.mul_left (factor d K t)) ?_ (after p b x f hr hm F A g H law)
  intro i
  unfold factor mass
  positivity

end
end YMCS.Ward
