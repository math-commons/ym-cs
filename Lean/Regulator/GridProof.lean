import LegReach

namespace YMCS.Ward.Path
open Torus Torus.Prediction
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section
variable {M : Shape} {Z J : Type*} [PseudoMetricSpace Z] {b : Site M → Z}
    (H : Grid b) (o z : Site M) (ω : Weight (J →₀ ℕ)) (A : Links M (Series J))
    {a c : ℝ}

def sees (b : Site M → Z) (a : ℝ) := ∀ y, dist (b y) (b z) ≤
    4*(dist (b z) (b o)+1) → ∀ i, cost ω (A y i) ≤ a

def faces (b : Site M → Z) (c : ℝ) := ∀ y, dist (b y) (b z) ≤
    4*(dist (b z) (b o)+1) → ∀ i j, cost ω (curl A y i j) ≤ c

include H

theorem full (ha : 0 ≤ a) (h : sees o z ω A b a)
    (y : Site M) (hy : dist (b y) (b o) ≤ dist (b z) (b o)+1) :
    cost ω (gauge o y A) ≤ 3*(dist (b z) (b o)+1)*a := by
  obtain ⟨e,f,g⟩ := three H o z y hy
  have term (v : Site M) (j : Axis) (t : segment o y v j b z) :
      cost ω (leg A v j (offset o y j)) ≤ (dist (b z) (b o)+1)*a :=
    (cost_leg ω A v j _ (fun k hk => h _ (t k hk) _)).trans
      (mul_le_mul_of_nonneg_right ((H.axis o y j).trans hy) ha)
  exact (addCost ω _ _).trans ((add_le_add ((addCost ω _ _).trans
    (add_le_add (term _ _ e) (term _ _ f))) (term _ _ g)).trans_eq (by ring))

theorem both (ha : 0 ≤ a) (h : sees o z ω A b a) (i : Axis) :
    cost ω (gradient o z A i) ≤ 6*(dist (b z) (b o)+1)*a := by
  have e := full H o z ω A ha h z (le_add_of_nonneg_right zero_le_one)
  have d' := (dist_triangle (b (z+d M i)) (b z) (b o)).trans
    ((add_le_add (H.hop z i) le_rfl).trans_eq (add_comm ..))
  exact (loss ω _ _).trans ((add_le_add (full H o z ω A ha h _ d') e).trans_eq (by ring))

theorem interior (hc : 0 ≤ c) (h : faces o z ω A b c) (i : Axis) (ok : close o z i) :
    cost ω (A z i - gradient o z A i) ≤ 2*(dist (b z) (b o)+1)*c := by
  obtain ⟨_,f,g⟩ := three H o z z (le_add_of_nonneg_right zero_le_one)
  have term (v : Site M) (j : Axis) (t : segment o z v j b z) :
      cost ω (strip A v i j (offset o z j)) ≤ (dist (b z) (b o)+1)*c :=
    (cost_strip ω A v i j _ (fun k hk => h _ (t k hk) _ _)).trans
      (mul_le_mul_of_nonneg_right ((H.axis o z j).trans (le_add_of_nonneg_right zero_le_one)) hc)
  rw [← neg,neg_sub]
  have split : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i
  rcases split with rfl|rfl|rfl
  · rw [across₀ o z A ok]
    exact (addCost ω _ _).trans ((add_le_add (term _ _ f) (term _ _ g)).trans_eq (by ring))
  · rw [across₁ o z A ok]
    exact (term _ _ g).trans (by nlinarith [mul_nonneg (dist_nonneg (x := b z) (y := b o)) hc])
  · rw [across₂ o z A ok,sub_self,zeroCost]; positivity

theorem all (ha : 0 ≤ a) (h : sees o z ω A b a) {t : ℝ} (ht : 0 < t)
    (hc : faces o z ω A b (a*t)) (side : ∀ i, 1 ≤ (M i).val * t) (i : Axis) :
    cost ω (A z i - gradient o z A i) ≤ 14*(dist (b z) (b o)+1)^2*a*t := by
  let R := dist (b z) (b o)+1
  have hr : 1 ≤ R := le_add_of_nonneg_left dist_nonneg
  have hr' : 0 < R := by linarith
  change _ ≤ 14*R^2*a*t
  by_cases ok : close o z i
  · apply (interior H o z ω A (by positivity) hc i ok).trans
    change 2*R*(a*t) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) ha) ht.le
  · have e := h z (by rw [dist_self]; positivity) i
    have l : 1 ≤ 2*R*t :=
      (side i).trans (mul_le_mul_of_nonneg_right (seam H o z ok) ht.le)
    have eq : a + 6*R*a = (1+6*R)*a := by ring
    refine (loss ω _ _).trans ((add_le_add e (both H o z ω A ha h i)).trans ?_)
    rw [eq]
    calc
      _ ≤ 7*R*a := mul_le_mul_of_nonneg_right (by linarith) ha
      _ ≤ 7*R*a*(2*R*t) := le_mul_of_one_le_right (by positivity) l
      _ = _ := by ring

end
end YMCS.Ward.Path
