import CenteredPaths
import LegCost

namespace YMCS.Ward.Path
open Torus Torus.Prediction
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

open Metric
variable {M : Shape} {Z : Type*} [PseudoMetricSpace Z] (b : Site M → Z)

/-- Any point assignment with these two metric properties is allowed.
The usual shortest-coordinate ℓ¹, ℓ² and ℓ∞ metrics all qualify. -/
structure Grid : Prop where
  hop : ∀ z i, dist (b (z+d M i)) (b z) ≤ 1
  axis : ∀ o z i, ((offset o z i).natAbs : ℝ) ≤ dist (b z) (b o)

variable {b} (H : Grid b)
include H

lemma trip (y : Site M) (j : Axis) (n : ℤ) :
    dist (b (walk y j n)) (b y) ≤ n.natAbs := by
  induction n using Int.induction_on with
  | zero => simp [here]
  | succ m ih =>
    rw [next,show ((m:ℤ)+1).natAbs = (m:ℤ).natAbs+1 by omega,Nat.cast_add,Nat.cast_one]
    exact (dist_triangle _ _ _).trans ((add_le_add (H.hop _ _) ih).trans_eq (add_comm ..))
  | pred m ih =>
    have h := H.hop (walk y j (-(m:ℤ)-1)) j
    rw [← next,sub_add_cancel,dist_comm] at h
    rw [show (-(m:ℤ)-1).natAbs = (-(m:ℤ)).natAbs+1 by omega,Nat.cast_add,Nat.cast_one]
    exact (dist_triangle _ _ _).trans ((add_le_add h ih).trans_eq (add_comm ..))

variable (o z y : Site M)
def segment (o y a : Site M) (j : Axis) (b : Site M → Z) (z : Site M) :=
  ∀ k : ℤ, k.natAbs ≤ (offset o y j).natAbs →
    dist (b (walk a j k)) (b z) ≤ 4*(dist (b z) (b o)+1)

lemma three (hy : dist (b y) (b o) ≤ dist (b z) (b o)+1) :
    segment o y o 0 b z ∧ segment o y (first o y) 1 b z ∧
    segment o y (second o y) 2 b z := by
  let R := dist (b z) (b o)+1
  have hr : 0 ≤ R := by unfold R; positivity
  have core (a : Site M) (j : Axis) (ha : dist (b a) (b o) ≤ 2*R) :
      segment o y a j b z := by
    intro k hk
    have h : (k.natAbs : ℝ) ≤ R := (Nat.cast_le.mpr hk).trans ((H.axis o y j).trans hy)
    have e := (dist_triangle _ _ _).trans (add_le_add (trip H a j k) ha)
    refine (dist_triangle _ (b o) _).trans ?_
    rw [dist_comm (b o)]
    change _ ≤ 4*R
    linarith only [e,h,show dist (b z) (b o) ≤ R from le_add_of_nonneg_right zero_le_one]
  have t : dist (b (first o y)) (b o) ≤ R :=
    (trip H o 0 _).trans ((H.axis o y 0).trans hy)
  refine ⟨core _ _ (by rw [dist_self]; positivity),core _ _ (by linarith only [t,hr]),core _ _ ?_⟩
  have u := (trip H (first o y) 1 _).trans ((H.axis o y 1).trans hy)
  exact (dist_triangle _ _ _).trans ((add_le_add u t).trans_eq (two_mul R).symm)

lemma seam {i : Axis} (h : ¬ close o z i) :
    ((M i).val : ℝ) ≤ 2*(dist (b z) (b o)+1) := by
  unfold close at h
  have y : ((M i).val : ℝ) ≤ 2*(((offset o z i).natAbs : ℝ)+1) := by exact_mod_cast (le_of_not_ge h)
  linarith [H.axis o z i]

end
end YMCS.Ward.Path
