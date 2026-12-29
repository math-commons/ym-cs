import PathRows
import PeriodDistance

namespace YMCS.Ward.Path
open Torus Torus.Prediction
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

variable {M : Shape} {J X ι : Type*} [Fintype X] {t μ C : ℝ}
    (z : X → Site M) (i : X → Axis) (k : X → ι) (o : Site M)
    (A : ι → Links M (Series J)) (p : J → Point M t)
    (F : Series X) (hm : 0 < μ) (ht : 0 < t) (hc : 0 ≤ C)

def atSlot (x : X) := A (k x) (z x) (i x)
def gradSlot (x : X) := gradient o (z x) (A (k x)) (i x)

variable (link : ∀ a y j, cost (w p hm.le {resize t (locate y)}) (A a y j) ≤ min 1 (C*t))
    (face : ∀ a y j l, cost (w p hm.le {resize t (locate y)}) (curl (A a) y j l) ≤ C*t*t)
    (side : ∀ j, 1 ≤ (M j).val * t)

include link face side ht hc

omit [Fintype X] in
theorem data (small : t ≤ 1/48) :
    Data p (locate ∘ z) (locate o) (resize t) hm.le
      (atSlot z i k A) (gradSlot z i k o A) μ (constant μ C) t := by
  have sh (u v : Point M 1) : μ * dist (resize t u) (resize t v) ≤ μ/48 * dist u v := by
    rw [scaled ht.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left small hm.le).trans_eq
      (by ring)) dist_nonneg

  have h (a) : Bounds locate (resize t) p hm.le (A a) μ C t :=
    ⟨actualGrid M,hm,ht,hc,side,sh,link a,face a⟩
  refine ⟨le_max_left _ _,ht,?_,fun x => links hm.le (h (k x)) _ _,
    fun x => (rows hm.le (h (k x)) o _ _).1,fun x => (rows hm.le (h (k x)) o _ _).2⟩
  intro u v
  exact (sh _ _).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

def price (μ C : ℝ) := max (3 * (constant μ C)^4) (48^4)

/-- The period may be one. The color alphabet and link labelling
are arbitrary. No use of a larger radius for the incoming function. -/
theorem power (t1 : t ≤ 1) {d : ℕ}
    (law : Laws F (atSlot z i k A) (gradSlot z i k o A) d) :
    cost (w p hm.le {resize t (locate o)}) (subst F (atSlot z i k A)) ≤
      (price μ C * t^d) * cost (w (locate ∘ z) hm.le {locate o}) F := by
  rcases le_or_gt t (1/48) with small|large
  · have h := data z i k o A p hm ht hc link face side small
    refine (transport _ _ _ _ _ hm.le _ _ _ h law).trans
      (mul_le_mul_of_nonneg_right ?_ (nonneg _ _))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have sh (u v : Point M 1) : μ * dist (resize t u) (resize t v) ≤ μ * dist u v := by
    rw [scaled ht.le]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg t1) hm.le
  have e := AbsoluteComposition.move p hm.le (locate ∘ z) hm.le {locate o} (resize t) F
    (atSlot z i k A) sh (fun x => (link (k x) (z x) (i x)).trans (min_le_left _ _))
  rw [Set.image_singleton] at e
  refine e.trans (le_mul_of_one_le_left (nonneg _ _) ?_)
  have hd := law.shape
  have h4 : 1 ≤ (48:ℝ)^4 * t^4 := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  exact h4.trans (mul_le_mul (le_max_right _ _)
    (pow_le_pow_of_le_one ht.le t1 (by omega)) (by positivity)
    ((by norm_num : (0:ℝ) ≤ 48^4).trans (le_max_right _ _)))

end
end YMCS.Ward.Path
