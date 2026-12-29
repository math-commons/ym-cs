import CellPower

namespace YMCS.Ward.Path
open Torus Torus.Prediction
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

open Finset Torus.Cells Torus.Schur.Estimate
variable (l : ℕ+) {M : Shape}

variable {X J ι : Type*} [Fintype X] {μ C K : ℝ} (hm : 0 < μ)
    (z : X → Site (fine l M)) (i : X → Axis) (k : X → ι)
    (A : ι → Links (fine l M) (Series J))
    (p : J → Point M 1) (F : Site (fine l M) → Series X)

open Real

def carry (y : Site M) :=
  ∑ x ∈ univ.filter (fun x => parent l M x = y), subst (F x) (atSlot z i k A)

def charge (μ C : ℝ) := exp (μ*3) * price μ C

lemma charge_pos : 0 ≤ charge μ C := mul_nonneg (exp_pos _).le
  (le_trans (by positivity : (0:ℝ) ≤ 48^4) (le_max_right _ _))

variable (hc : 0 ≤ C)
    (link : ∀ a y j, cost (w (corner l ∘ p) hm.le {resize (ratio l) (locate y)})
      (A a y j) ≤ min 1 (C*ratio l))
    (face : ∀ a y j h, cost (w (corner l ∘ p) hm.le {resize (ratio l) (locate y)})
      (curl (A a) y j h) ≤ C * ratio l * ratio l)
    (laws : ∀ x, Laws (F x) (atSlot z i k A) (gradSlot z i k x A) 4)
    (old : ∀ x, cost (w (locate ∘ z) hm.le {locate x}) (F x) ≤ K)
include hc link face laws old

theorem individual (x : Site (fine l M)) :
    cost (w p hm.le {locate (parent l M x)}) (subst (F x) (atSlot z i k A)) ≤
      charge μ C * ratio l ^ 4 * K := by
  have law := laws x
  have e := power z i k x A (corner l ∘ p) (F x) hm (ratio_pos l) hc
    link face (countSide l) (ratio_one l) law
  have pay : 0 ≤ price μ C := (by positivity : (0:ℝ) ≤ 48^4).trans (le_max_right _ _)
  refine (shiftCost l p hm.le x _).trans ?_
  refine (mul_le_mul_of_nonneg_left (e.trans
    (mul_le_mul_of_nonneg_left (old x) (by positivity))) (exp_pos _).le).trans_eq ?_
  rw [charge]; ring

/-- Transport the entire family, moving each anchor once. l may be
the product of an arbitrarily long interval of block sizes. -/
theorem transfer (hk : 0 ≤ K) (y : Site M) :
    cost (w p hm.le {locate y}) (carry l z i k A F y) ≤
      charge μ C * ratio l * K := by
  let E := univ.filter fun x => parent l M x = y
  have he : (E.card : ℝ) ≤ (l.val:ℝ)^3 := by exact_mod_cast cube l y
  have hp : 0 ≤ charge μ C := charge_pos
  refine (sumCost _ _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ E, charge μ C * ratio l ^ 4 * K := by
      apply sum_le_sum
      intro x hx
      have q := individual l hm z i k A p F hc link face laws old x
      rw [(mem_filter.mp hx).2] at q
      exact q
    _ = E.card * (charge μ C * ratio l ^ 4 * K) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (l.val:ℝ)^3 * (charge μ C * ratio l ^ 4 * K) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by
      calc
        _ = charge μ C * ((l.val:ℝ)^3 * ratio l ^ 4) * K := by ring
        _ = _ := by rw [cancel_cube]

end
end YMCS.Ward.Path
