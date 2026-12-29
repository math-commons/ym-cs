import LinearWard

/-!
# A third power with linear dependence on the ordinary curl
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Metric Real
open scoped Topology Classical
namespace YMCS.Ward.Curvature
open YMCS.SpatialCost YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.RowSubstitution
open YMCS.Ward
variable {Y J X Z : Type} [PseudoMetricSpace Y] [Finite Y] [PseudoMetricSpace Z] [Finite Z]
variable {p : J → Y} {b : X → Z} {x : Z} {f : Z → Y} {r μ : ℝ} {hr : 0 ≤ r}
variable {F : Series X} {A g : X → Series J} {K B t : ℝ}


lemma Split.term (h : Split p b x f hr A g μ K B t) (hm : 0 ≤ μ)
    (law : Ward.Laws F A g 3) (m : X →₀ ℕ) :
    cost (w p hr {f x}) (block F A m - Ward.correction F A g 3 m) ≤
      B * Ward.factor 3 K t * mass b x F μ m := by
  have ht := h.raw.small
  have hk := h.raw.big
  have hb := h.big
  simp only [Ward.correction,show 3 ≠ 4 by decide,if_false,add_zero,show 3-1 = 2 by decide]
  by_cases e : (slots m).card = 2
  · rw [homogeneous,if_pos e]
    exact h.pair hm F m e
  rw [homogeneous,if_neg e,sub_zero]
  by_cases d : 3 ≤ (slots m).card
  · refine (Ward.high p b x f hr hm F A A h.raw m (by decide : 3 ≤ 4) d).trans ?_
    have q : 0 ≤ mass b x F μ m := by unfold mass;positivity
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by unfold Ward.factor;positivity) hb) q
  rw [block,law.start m (by omega),atom,AddMonoidAlgebra.single_zero,
    UniformSpace.Completion.coe_zero,zero_mul,zeroCost]
  unfold mass Ward.factor
  positivity

theorem Split.transport [Fintype X] (h : Split p b x f hr A g μ K B t) (hm : 0 ≤ μ)
    (law : Ward.Laws F A g 3) :
    cost (w p hr {f x}) (subst F A) ≤
      B * Ward.factor 3 K t * cost (w b hm {x}) F := by
  have u (i) : ‖A i‖ ≤ 1 :=
    (boundNorm _ _).trans ((h.raw.angle i).trans (min_le_left _ _))
  have e := ((exists_action A u F).1.hasSum).sub (cancel F A g law)
  rw [sub_zero] at e
  have ht := h.raw.small
  have hk := h.raw.big
  have hb := h.big
  have a : HasSum (mass b x F μ) (cost (w b hm {x}) F) :=
    (converges (w b hm {x}) F).hasSum
  refine sumLimit _ e (a.mul_left (B * Ward.factor 3 K t)) ?_ (h.term hm law)
  intro i
  unfold Ward.factor mass
  positivity

#print axioms Split.term
#print axioms Split.transport

end YMCS.Ward.Curvature
