import FluxStrip

/-!
# Split straight averages on all coarse corners
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Flux
open Torus Torus.Cells Torus.Prediction Finset
open scoped Classical
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
variable {M : Shape} {l : ℕ+} {τ β r c b D γ J : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F}
variable {x y : Site (fine l M)} {u v : Row M} {a a' b' : ℝ}
open Axial
variable {A : Links (fine l M) (Row M)} {V : Finset Axis}

lemma detour_price (h : Extension B r D) (hr : 0 ≤ r) (hd : 0 < D)
    (y : Site M) (i e : Axis) (v : Seeds l) :
    Split r (Cells.start l y) (detour (Cells.start l y) i (fieldAt B e) (walks l v)) 0
      (6*Real.exp (r*7)*D) := by
  have q : ((walks l v).length:ℝ) ≤ 6*l.val := by
    exact_mod_cast (MeanSeries.walk_length l v).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have a : dist (scaledSite l (Cells.start l y)) (scaledSite l (Cells.start l y)) +
      (walks l v).length*(1/(l.val:ℝ)) ≤ 6 := by
    rw [dist_self,zero_add]
    exact (mul_le_mul_of_nonneg_right q (by positivity)).trans_eq (by field_simp)
  refine (along (from_faces h e) hr _ _ i _ a).mono le_rfl ?_
  unfold Ward.Path.ratio
  exact (mul_le_mul_of_nonneg_right q (by positivity)).trans_eq (by field_simp)

lemma detour_mean (h : Extension B r D) (hr : 0 ≤ r) (hd : 0 < D)
    (y : Site M) (i e : Axis) :
    Split r (Cells.start l y) (meanError B y i e) 0 (6*Real.exp (r*7)*D) := by
  have q := uniform_sum univ _ (fun v _ => detour_price h hr hd y i e v)
  have t := q.times (by positivity : 0 ≤ (Fintype.card (Seeds l):ℝ)⁻¹)
  rw [card_univ,inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)] at t
  exact t

def cornerBound (τ γ J r D : ℝ) := 1 + τ * total γ J + 6*Real.exp (r*7)*D

lemma at_corners (ht : 0 < τ) (old : Solved τ (fine l M) β C F)
    (h : Decays (Schur.step l M τ C) γ J) (pg : 0 < γ) (pj : 0 < J)
    (s : r ≤ γ/2) (f : Extension B r D) (hr : 0 ≤ r) (hd : 0 < D)
    (y : Site M) (i e : Axis) :
    Split r (Cells.start l y) (Axial.avg (Cells.start l y) i (fieldAt B e))
      (l.val:ℝ)⁻¹ ((l.val:ℝ)⁻¹ * cornerBound τ γ J r D) := by
  have q := (predict ht old B h pg pj s y i e).sub (detour_mean f hr hd y i e)
  rw [mean_jet,add_sub_cancel_right,add_zero] at q
  simpa only [Axial.avg,cornerBound,abs_of_pos (by positivity : 0 < (l.val:ℝ)⁻¹),mul_one] using q.scale (l.val:ℝ)⁻¹

#print axioms detour_price
#print axioms detour_mean
#print axioms at_corners

end YMCS.Descent.Flux
