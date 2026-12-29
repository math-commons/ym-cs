import WardFrame

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

variable {Y J X Z : Type*} [PseudoMetricSpace Y] [Finite Y] (p : J → Y)
    [PseudoMetricSpace Z] [Finite Z] (b : X → Z) (x : Z) (f : Z → Y)
    {r μ : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ μ) (F : Series X)
    (A g : X → Series J) {K t : ℝ}

open Real
variable (H : Data p b x f hr A g μ K t)
include H hm
lemma slotBound (m : X →₀ ℕ) (i : Σ _ : X, ℕ) (hi : i ∈ slots m) :
    let a := K*t*exp (μ * diam (footprint b x m) / 6)
    cost (w p hr {f (b i.1)}) (A i.1) ≤ a ∧
    cost (w p hr {f (b i.1)}) (g i.1) ≤ a ∧
    cost (w p hr {f (b i.1)}) (A i.1 - g i.1) ≤ a*t := by
  have ht := H.small
  have hk := H.big
  have e (j : X) (hj : b j ∈ footprint b x m) :
      K*t*exp (μ * dist (b j) x / 6) ≤ K*t*exp (μ * diam (footprint b x m) / 6) := by
    have hd : dist (b j) x ≤ diam (footprint b x m) := dist_le_diam_of_mem (Set.toFinite _).isBounded hj (Or.inl rfl)
    gcongr
  refine ⟨((H.angle _).trans (min_le_right _ _)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))),?_,?_⟩
  · exact (H.grad _).trans (e _ (lands b x m i hi))
  · exact (H.loop _).trans (mul_le_mul_of_nonneg_right (e _ (lands b x m i hi)) ht.le)

theorem pay (m : X →₀ ℕ) {d : ℕ} {G : Series J} {y : ℝ} (hy : 0 ≤ y)
    (e : cost (w p hr (f '' footprint b x m)) G ≤
      exp (r * diam (f '' footprint b x m)) * ‖entry m F‖ * y)
    (paid : exp (μ * diam (footprint b x m)/2) * y ≤
      factor d K t * exp (μ * diam (footprint b x m))) :
    cost (w p hr {f x}) G ≤ factor d K t * mass b x F μ m := by
  have step := (mul_le_mul_of_nonneg_right
    (reduced p b x f hr hm A g H m) hy).trans paid
  refine (forget p hr (anchored b x f m) G).trans (e.trans ?_)
  rw [mul_right_comm,mass,← mul_assoc (factor _ _ _)]
  exact mul_le_mul_of_nonneg_right step (norm_nonneg _)

theorem high (m : X →₀ ℕ) {d : ℕ} (hd : d ≤ 4) (hn : d ≤ (slots m).card) :
    cost (w p hr {f x}) (block F A m) ≤ factor d K t * mass b x F μ m := by
  have hK := H.big
  have ht := H.small
  have e := monomial p hr (slots m) (entry m F) (fun z => A z.1)
    (b := fun z => f (b z.1)) (a := min 1 (K*t)) (hit b x f m)
    (fun i _ => H.angle i.1) (by positivity)
  exact pay p b x f hr hm F A g H m (y := (min 1 (K*t)) ^ (slots m).card)
    (by positivity) e (large hK ht.le hd hn (by positivity))

theorem pair (m : X →₀ ℕ) (hn : (slots m).card = 2) :
    cost (w p hr {f x}) (block F (fun i => A i - g i) m) ≤
      factor 4 K t * mass b x F μ m := by
  have ht := H.small
  have hk := H.big
  let a := K*t*exp (μ * diam (footprint b x m) / 6)
  have h := slotBound p b x f hr hm A g H m
  have ha : 0 < a := by unfold a; positivity
  have e := monomial p hr (slots m) (entry m F) (fun z => A z.1 - g z.1)
    (b := fun z => f (b z.1)) (a := a*t) (hit b x f m)
    (fun i hi => (h i hi).2.2) (by positivity)
  rw [hn] at e
  exact pay p b x f hr hm F A g H m (y := (a*t)^2)
    (by positivity) e (two_more hk ht.le (by positivity))

theorem subtract (m : X →₀ ℕ) (hn : (slots m).card ≤ 3) :
    cost (w p hr {f x}) (block F A m - block F g m) ≤
      factor ((slots m).card + 1) K t * mass b x F μ m := by
  have ht := H.small
  have hk := H.big
  let a := K*t*exp (μ * diam (footprint b x m) / 6)
  have h := slotBound p b x f hr hm A g H m
  have ha : 0 < a := by unfold a; positivity
  have e := telescope p hr (slots m) (entry m F) (fun z => A z.1) (fun z => g z.1)
    (b := fun z => f (b z.1)) (a := a) (d := a*t) (hit b x f m)
    (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1)
    (fun i hi => (h i hi).2.2) ha (by positivity)
  rw [show (slots m).card * (a*t) / a = (slots m).card * t by field_simp,
    mul_assoc (_ * ‖entry m F‖)] at e
  refine pay p b x f hr hm F A g H m (y := a^(slots m).card * ((slots m).card * t))
    (by positivity) e ?_
  rw [← mul_assoc]
  exact one_more hk ht.le hn (by positivity)

end
end YMCS.Ward
