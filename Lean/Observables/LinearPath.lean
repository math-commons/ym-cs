import LinearPrice

/-!
# Separating the gradient and the loop in the periodic path estimate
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

open YMCS.Torus YMCS.Torus.Prediction YMCS.Ward.Path
open YMCS.AnalyticHistory (tail axis color)
variable {M : Shape} {C : ℝ} {hm : 0 < μ}


lemma widen (h : 1 ≤ B) (μ C : ℝ) : constant μ (C*B) ≤ constant μ C * B := by
  have n : 0 ≤ B := zero_le_one.trans h
  unfold constant
  rw [max_mul_of_nonneg _ _ n,max_mul_of_nonneg _ _ n,one_mul]
  apply max_le (h.trans (le_max_left _ _))
  apply le_trans _ (le_max_right _ _)
  apply max_le_max le_rfl
  exact le_of_eq (by ring)

omit [Finite Z] in
lemma strong_gradient (p : J → Y) (b : Site M → Z) (f : Z → Y)
    (A : Links M (Series J)) (ht : 0 < t) (hc : 0 ≤ C)
    (grid : Grid b) (sh : ∀ x y, r * dist (f x) (f y) ≤ μ/48 * dist x y)
    (link : ∀ z i, cost (w p hr {f (b z)}) (A z i) ≤ min 1 (C*t))
    (hm : 0 < μ) (o z : Site M) (i : Axis) :
    cost (w p hr {f (b z)}) (gradient o z A i) ≤
      constant μ C * t * exp (μ * dist (b z) (b o) / 6) := by
  have u : sees o z (w p hr {f (b z)}) A b
      (exp (μ*(dist (b z) (b o)+1)/12) * (C*t)) := by
    intro y hy j
    refine (moveCost p hr _ (f (b y)) _).trans
      (mul_le_mul ?_ ((link y j).trans (min_le_right _ _)) (nonneg _ _) (exp_pos _).le)
    rw [dist_comm (b y)] at hy
    refine exp_le_exp.mpr ((sh _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ μ/48)).trans_eq (by ring)
  have pay := absorb (dist_nonneg (x := b z) (y := b o)) hm hc ht.le
  refine (both grid o z _ A (by positivity) u i).trans (le_trans ?_ pay)
  exact mul_le_mul_of_nonneg_right (by nlinarith [dist_nonneg (x := b z) (y := b o)])
    (by positivity)

omit [Finite Z] in
lemma split_rows (p : J → Y) (b : Site M → Z) (f : Z → Y)
    (A : Axis → Links M (Series J)) (ht : 0 < t) (hc : 0 ≤ C) (hb : 1 ≤ B)
    (grid : Grid b) (sh : ∀ x y, r * dist (f x) (f y) ≤ μ/48 * dist x y)
    (link : ∀ a z i, cost (w p hr {f (b z)}) (A a z i) ≤ min 1 (C*t))
    (face : ∀ a z i j, cost (w p hr {f (b z)}) (curl (A a) z i j) ≤ C*B*t*t)
    (side : ∀ i, 1 ≤ (M i).val * t) (hm : 0 < μ) (o : Site M) :
    Split p (b ∘ tail) (b o) f hr (atSlot tail axis color A)
      (gradSlot tail axis color o A) μ (constant μ C) B t := by
  have big : 1 ≤ constant μ C := le_max_left _ _
  have bt : C ≤ C*B := le_mul_of_one_le_right hc hb
  have lb (a z i) := (link a z i).trans
    (min_le_min le_rfl (mul_le_mul_of_nonneg_right
      (show C ≤ constant μ C from (le_max_left _ _).trans (le_max_right _ _)) ht.le))
  have e (a) : Bounds b f p hr (A a) μ (C*B) t :=
    ⟨grid,hm,ht,hc.trans bt,side,sh,fun z i => (link a z i).trans
      (min_le_min le_rfl (mul_le_mul_of_nonneg_right bt ht.le)),face a⟩
  refine ⟨⟨big,ht,shortened hr (e 0),fun x => lb _ _ _,?_,?_⟩,hb,?_,?_⟩
  · intro i
    exact ((lb _ _ _).trans (min_le_right _ _)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
  · intro i
    rw [sub_self,zeroCost];positivity
  · intro i
    exact strong_gradient p b f (A (color i)) ht hc grid sh (link _) hm o _ _
  · intro i
    refine (rows hr (e (color i)) o (tail i) (axis i)).2.trans ?_
    rw [show _ * t * exp _ * t * B =
      constant μ C * B * t * exp (μ * dist (b (tail i)) (b o) / 6) * t by
      change constant μ C * t * exp (μ * dist (b (tail i)) (b o) / 6) * t * B = _
      ring]
    gcongr
    exact widen hb _ _

#print axioms widen
#print axioms strong_gradient
#print axioms split_rows

end YMCS.Ward.Curvature
