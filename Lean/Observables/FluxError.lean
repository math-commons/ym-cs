import FluxCorners

/-!
# The axial interpolation error consists entirely of coarse curls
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

lemma side_bound (h : Bending r b A) (hr : 0 ≤ r)
    (x : Site (fine l M)) (i j : Axis) (n : ℕ) (e : n ≤ l.val) :
    Split r x (slab (floorAt l x i) i j n A) 0 (l.val*(Real.exp (r*2)*b)) :=
  strip_sum h hr _ _ _ _ _ e (fun k w => Axial.near x i k (w.le.trans e))

lemma split_error (h : Bending r b A) (hr : 0 ≤ r)
    (x : Site (fine l M)) (i j : Axis) :
    Split r x (err i A x j) 0 (extra l r b) := by
  have hn := (h 0 0 0).nn
  simp only [err,Pi.sub_apply]
  by_cases e : j = i
  · subst j
    rw [Axial.normal]
    simp only [interp,if_true,sub_self]
    exact (blank r x).mono le_rfl (by unfold Axial.extra;positivity)
  rw [beside _ _ _ _ (Ne.symm e),add_sub_cancel_left]
  obtain ⟨a,t⟩ := frac_bounds x i
  have z := side_bound h hr x i j _ (show pos l x i ≤ l.val from (Schur.Estimate.residue l M x i).isLt.le)
  have f := ((side_bound h hr x i j _ le_rfl).times a).mono le_rfl
    (mul_le_of_le_one_left (by positivity) t)
  exact (z.sub f).mono (by simp) (le_of_eq (by unfold Axial.extra;ring))

lemma split_average (h : Bending r b A) (hr : 0 ≤ r)
    (x : Site (fine l M)) (i j : Axis) :
    Split r x (Axial.avg x j (err i A)) 0 (Real.exp (r*1)*extra l r b) := by
  have v := uniform_sum (range l.val) _ fun k e =>
    (split_error h hr (go x j k) i j).shift hr (Axial.axis_dist x j k (mem_range.mp e).le)
  have w := v.times (by positivity : 0 ≤ (l.val:ℝ)⁻¹)
  rw [card_range,inv_mul_cancel_left₀ (by positivity)] at w
  exact w

#print axioms side_bound
#print axioms split_error
#print axioms split_average

end YMCS.Descent.Flux
