import WindowHistory
import DilatedTail

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

open Degrees
variable {J : Type} {a σ R : ℝ}

/-- Input coefficients are normalized at the large radius. Moving
to the fraction σ of this radius rescales both input and output. -/
def residual (σ : ℝ) (F : Series J) := σ⁻¹ • dilate σ (fromDegree 2 F)

theorem residual_bound (h : 0 < σ) (u : σ ≤ 1) (W : Weight (J →₀ ℕ))
    (F : Series J) (hf : cost W F ≤ R) :
    cost W (residual σ F) ≤ σ*R := by
  rw [residual,scaleCost,abs_of_pos (inv_pos.mpr h)]
  refine (mul_le_mul_of_nonneg_left ((dilate_cost h.le u W F 2).trans
    (mul_le_mul_of_nonneg_left hf (sq_nonneg _))) (inv_pos.mpr h).le).trans_eq ?_
  field_simp

variable {s : ℝ} {hs : 0 < s} {M H : Shape} {A : ℝ}

/-- The reference P can be chosen as the normalized linear part.
Only an upper bound on the full nonlinear remainder is required at
the large radius. Neither Cauchy estimates nor higher derivatives
are requested at the iteration radius. -/
inductive AtScale (hs : 0 < s) (A R σ : ℝ) {M : Shape} :
    {H : Shape} → Map H M → Map H M → Prop where
  | step (l : ℕ+) (price : cellCost s l ≤ A)
      (P S : Map (fine l M) M) (dest : P.dest = parent l M) (same : S.dest = P.dest)
      (F : Letter (fine l M) → Series (Letter M))
      (ref : ∀ i, cost (atEdge l hs i) (P.rows i) ≤ 1/2)
      (full : ∀ i, cost (atEdge l hs i) (F i) ≤ R)
      (eval : ∀ i, S.rows i = P.rows i + residual σ (F i)) : AtScale hs A R σ P S

theorem AtScale.comparison {P S : Map H M} (b : AtScale hs A R σ P S)
    (r : 0 ≤ R) (h : 0 < σ) (u : σ ≤ 1) (small : σ*R ≤ 1/2) :
    CloseMaps hs A (2*(σ*R)) P S := by
  cases b with
  | step l price T Q dest same F linear full eq =>
    rw [show 2*(σ*R) = σ*R/(1-1/2) by ring]
    refine from_links l T Q dest (same.trans dest) (by norm_num) (mul_nonneg h.le r)
      linear ?_ ?_ price
    · intro i
      rw [eq]
      refine (addCost _ _ _).trans ((add_le_add (linear i)
        (residual_bound h u _ _ (full i))).trans ?_)
      linarith
    · intro i
      rw [eq,sub_add_cancel_left,← neg_one_smul ℝ,scaleCost,abs_neg,abs_one,one_mul]
      exact residual_bound h u _ _ (full i)


end
end YMCS.AnalyticHistory
