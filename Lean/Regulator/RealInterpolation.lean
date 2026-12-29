import CenteredPair
/-! Real-variable alternative for the sparse Hessian test.
A Lipschitz bound for the second derivative at zero need not be localized. Two real differences
recover decay of both lower derivatives at the center. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : E → V} {h L R J : ℝ}

lemma read_linear (hp : 0 < h) (hj : 0 ≤ J) (hl : 0 ≤ L) {P : E →L[ℝ] V}
    (a : ∀ x ∈ closedBall 0 h, DifferentiableAt ℝ f x)
    (b : ∀ x ∈ closedBall 0 h, ‖f x‖ ≤ J)
    (c : ∀ x ∈ closedBall 0 h, ‖fderiv ℝ f x - P‖ ≤ L) :
    ‖P‖ ≤ 2*J/h + L := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have n : ‖h • x‖ = h := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hx,mul_one]
  have u : h • x ∈ closedBall (0:E) h := by simp [n]
  have z : (0:E) ∈ closedBall (0:E) h := mem_closedBall_self hp.le
  have d := (convex_closedBall (0:E) h).norm_image_sub_le_of_norm_fderiv_le' a c z u
  rw [sub_zero,n] at d
  have r := norm_sub_le (f (h • x)-f 0) (f (h • x)-f 0-P (h • x))
  rw [sub_sub_cancel,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at r
  have w := (norm_sub_le _ _).trans (add_le_add (b _ u) (b _ z))
  rw [← mul_le_mul_iff_right₀ hp]
  field_simp
  rw [map_smul] at d
  linarith only [r,w,d]

def ThreeBounds (f : E → V) (R J L : ℝ) :=
  ∀ x ∈ closedBall (0:E) R,
    DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (fderiv ℝ f) x ∧
    ‖f x‖ ≤ J ∧ ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) 0‖ ≤ L * ‖x‖

lemma second_control (hp : 0 < h) (hj : 0 ≤ J) (hl : 0 ≤ L)
    (s : ThreeBounds f (2*h) J L) :
    ‖fderiv ℝ (fderiv ℝ f) 0‖ ≤ 4*J/h^2 + 2*L*h := by
  let T := fderiv ℝ (fderiv ℝ f) 0
  let U := closedBall (0:E) (2*h)
  have c : Convex ℝ U := convex_closedBall _ _
  have b (z : E) (hz : z ∈ U) : ‖fderiv ℝ (fderiv ℝ f) z - T‖ ≤ 2*L*h := by
    have y := (s z hz).2.2.2
    have d : ‖z‖ ≤ 2*h := by simpa [U] using hz
    exact y.trans ((mul_le_mul_of_nonneg_left d hl).trans_eq (by ring))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  let v := h • u
  have n : ‖v‖ = h := by unfold v; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hu,mul_one]
  have both (x : E) (hx : x ∈ closedBall 0 h) : x ∈ U ∧ x+v ∈ U := by
    simp only [U,mem_closedBall,dist_zero_right] at hx ⊢
    constructor
    · linarith
    · linarith [norm_add_le x v]
  let g := fun x : E => f (x+v)-f x
  have diff (x : E) (hx : x ∈ closedBall 0 h) :
      HasFDerivAt g (fderiv ℝ f (x+v) - fderiv ℝ f x) x := by
    obtain ⟨a,d⟩ := both x hx
    exact ((s _ d).1.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const v)).sub
      (s _ a).1.hasFDerivAt
  have size (x : E) (hx : x ∈ closedBall 0 h) : ‖g x‖ ≤ 2*J := by
    obtain ⟨a,d⟩ := both x hx
    exact (norm_sub_le _ _).trans ((add_le_add (s _ d).2.2.1 (s _ a).2.2.1).trans_eq
      (two_mul _).symm)
  have near (x : E) (hx : x ∈ closedBall 0 h) :
      ‖fderiv ℝ g x - T v‖ ≤ 2*L*h*h := by
    obtain ⟨a,d⟩ := both x hx
    have q := c.norm_image_sub_le_of_norm_fderiv_le' (fun z hz => (s z hz).2.1) b a d
    rw [add_sub_cancel_left,n] at q
    rw [(diff x hx).fderiv]; exact q
  have t := read_linear hp (by positivity) (by positivity) (fun x hx => (diff x hx).differentiableAt) size near
  unfold v at t
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at t
  rw [← mul_le_mul_iff_right₀ hp]
  exact t.trans_eq (by field_simp; ring)

lemma first_control (hp : 0 < h) (hj : 0 ≤ J) (hl : 0 ≤ L)
    (s : ThreeBounds f (2*h) J L) :
    ‖fderiv ℝ f 0‖ ≤ 6*J/h + 3*L*h^2 := by
  have sub : closedBall (0:E) h ⊆ closedBall 0 (2*h) := closedBall_subset_closedBall (by linarith)
  let P := 4*J/h^2 + 2*L*h + L*h
  have np : 0 ≤ P := by unfold P; positivity
  have b (x : E) (hx : x ∈ closedBall 0 h) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ P := by
    have w := (s x (sub hx)).2.2.2
    have d : ‖x‖ ≤ h := by simpa using hx
    exact (norm_le_norm_sub_add (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) 0)).trans
      ((add_le_add (w.trans (mul_le_mul_of_nonneg_left d hl)) (second_control hp hj hl s)).trans_eq
        (add_comm _ _))
  have z (x : E) (hx : x ∈ closedBall 0 h) : ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ P*h := by
    have a := (convex_closedBall (0:E) h).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (s y (sub hy)).2.1) b (mem_closedBall_self hp.le) hx
    rw [sub_zero] at a
    exact a.trans (mul_le_mul_of_nonneg_left (by simpa using hx) np)
  refine (read_linear hp hj (mul_nonneg np hp.le) (fun x hx => (s x (sub hx)).1)
    (fun x hx => (s x (sub hx)).2.2.1) z).trans_eq ?_
  unfold P
  field_simp
  ring

def slopeCost (R K L : ℝ) := 6*K/R + 3*L*R^2
def bendCost (R K L : ℝ) := 4*K/R^2 + 2*L*R

theorem interpolated {δ K : ℝ} (d : ℕ) (hr : 0 < R) (hd : 0 < δ) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (s : ThreeBounds f (2*R) (K * Real.exp (-δ * d)) L) :
    ‖fderiv ℝ f 0‖ ≤ slopeCost R K L * Real.exp (-(2*δ/3)*d) ∧
    ‖fderiv ℝ (fderiv ℝ f) 0‖ ≤ bendCost R K L * Real.exp (-(δ/3)*d) := by
  let q := Real.exp (-(δ/3)*d)
  have qp : 0 < q := Real.exp_pos _
  have ql : q ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (Nat.cast_nonneg _))
  have eq : q^3 = Real.exp (-δ*d) := by unfold q; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have eq' : q^2 = Real.exp (-(2*δ/3)*d) := by unfold q; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have b : ThreeBounds f (2*(R*q)) (K*q^3) L := by
    rw [eq]
    exact fun x hx => s x (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le ql) (by norm_num)) hx)
  rw [← eq']
  constructor
  · exact (first_control (by positivity) (by positivity) hl b).trans_eq
      (by unfold slopeCost; field_simp)
  · change _ ≤ bendCost R K L * q
    exact (second_control (by positivity) (by positivity) hl b).trans_eq
      (by unfold bendCost; field_simp)

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
