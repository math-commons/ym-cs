import GridProof
import AnchorShift

namespace YMCS.Ward.Path
open Torus Torus.Prediction
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

open Real
variable {M : Shape} {Y Z J : Type*} [PseudoMetricSpace Y] [Finite Y]
    [PseudoMetricSpace Z] (b : Site M → Z)
    (f : Z → Y) (p : J → Y) {r μ : ℝ} (hr : 0 ≤ r)
    (A : Links M (Series J)) {C t : ℝ}

structure Bounds (μ C t : ℝ) : Prop where
  grid : Grid b
  rate : 0 < μ
  pos : 0 < t
  nn : 0 ≤ C
  side : ∀ i, 1 ≤ (M i).val * t
  move : ∀ u v, r * dist (f u) (f v) ≤ μ/48 * dist u v
  link : ∀ z i, cost (w p hr {f (b z)}) (A z i) ≤ min 1 (C*t)
  face : ∀ z i j, cost (w p hr {f (b z)}) (curl A z i j) ≤ C*t*t

variable {b f p A} (H : Bounds b f p hr A μ C t)
    (o z : Site M)
include H

lemma allowance (y : Site M) (hy : dist (b y) (b z) ≤ 4*(dist (b z) (b o)+1)) :
    exp (r * dist (f (b z)) (f (b y))) ≤ exp (μ*(dist (b z) (b o)+1)/12) := by
  have hm := H.rate
  rw [dist_comm (b y)] at hy
  refine exp_le_exp.mpr ((H.move (b z) (b y)).trans ?_)
  exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ μ/48)).trans_eq (by ring)

theorem localBounds :
    let a := exp (μ*(dist (b z) (b o)+1)/12) * (C*t)
    sees o z (w p hr {f (b z)}) A b a ∧ faces o z (w p hr {f (b z)}) A b (a*t) := by
  have hc := H.nn
  have ht := H.pos
  constructor
  · intro y hy i
    exact (moveCost p hr _ (f (b y)) _).trans
      (mul_le_mul (allowance hr H o z y hy) ((H.link y i).trans (min_le_right _ _))
        (nonneg _ _) (exp_pos _).le)
  · intro y hy i j
    refine (moveCost p hr _ (f (b y)) _).trans ?_
    exact (mul_le_mul (allowance hr H o z y hy) (H.face y i j) (nonneg _ _) (exp_pos _).le).trans_eq
      (by ring)

theorem rows (i : Axis) :
    let a := constant μ C * t * exp (μ*dist (b z) (b o)/6)
    cost (w p hr {f (b z)}) (gradient o z A i) ≤ a ∧
    cost (w p hr {f (b z)}) (A z i - gradient o z A i) ≤ a*t := by
  obtain ⟨u,v⟩ := localBounds hr H o z
  have ht := H.pos
  have hc := H.nn
  have pay := absorb (dist_nonneg (x := b z) (y := b o)) H.rate hc ht.le
  constructor
  · refine (both H.grid o z _ A (by positivity) u i).trans (le_trans ?_ pay)
    exact mul_le_mul_of_nonneg_right (by nlinarith [dist_nonneg (x := b z) (y := b o)])
      (by positivity)
  · exact (all H.grid o z _ A (by positivity) u ht v H.side i).trans
      (mul_le_mul_of_nonneg_right pay ht.le)

lemma shortened (u v : Z) : r * dist (f u) (f v) ≤ μ / 2 * dist u v := by
  have hm := H.rate
  exact (H.move _ _).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

lemma links (i : Axis) : cost (w p hr {f (b z)}) (A z i) ≤ min 1 (constant μ C*t) :=
  (H.link z i).trans (min_le_min le_rfl
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) H.pos.le))

end
end YMCS.Ward.Path
