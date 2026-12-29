import FiniteStrip

/-! Local disks around individual mesh points suffice. The next
difference quotient agrees with the original function at the mesh
points, even if the local continuations have not been glued. -/
namespace YMCS.MeshCauchy
open Complex Metric
variable {f : ℂ → ℂ} {M h s r : ℝ} {u : ℂ}

theorem oscillation (hr : 0 < r) (_hs : 0 ≤ s)
    (hf : ∀ z : ℂ, ‖z‖ ≤ s+r → DifferentiableAt ℂ f z)
    (b : ∀ z : ℂ, ‖z‖ ≤ s+r → ‖f z‖ ≤ M)
    {x y : ℂ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) :
    ‖f y - f x‖ ≤ M/r * ‖y-x‖ := by
  let L := closedBall (0:ℂ) s
  have small (w : ℂ) (hw : w ∈ L) : ‖w‖ ≤ s := by simpa [L,mem_closedBall] using hw
  have a (w : ℂ) (hw : w ∈ L) : ‖deriv f w‖ ≤ M/r := by
    have inside (z : ℂ) (hz : z ∈ closedBall w r) : ‖z‖ ≤ s+r := by
      rw [mem_closedBall,dist_eq_norm] at hz
      calc
        _ = ‖w+(z-w)‖ := by rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (small w hw) hz)
    apply norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · have diff : DifferentiableOn ℂ f (closedBall w r) :=
        fun z hz => (hf z (inside z hz)).differentiableWithinAt
      exact diff.diffContOnCl_ball (Set.Subset.refl _)
    · exact fun z hz => b z (inside z (sphere_subset_closedBall hz))
  have cv : Convex ℝ L := convex_closedBall _ _
  exact cv.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hf w ((small _ hw).trans (by linarith))) a
    (by simpa [L,mem_closedBall] using hx) (by simpa [L,mem_closedBall] using hy)

def equivariant (s h : ℝ) (u : ℂ) (f : ℂ → ℂ) :=
  ∀ n : ℕ, (n+1:ℝ)*h ≤ s → f ((n:ℂ)*h+h) = u*f ((n:ℂ)*h)

noncomputable def difference (h : ℝ) (u : ℂ) (f : ℂ → ℂ) (z : ℂ) := (f (z+h) - f z)/(u-1)

theorem same_value (e : equivariant s h u f) (hu : 0 < ‖u-1‖)
    (n : ℕ) (a : (n+1:ℝ)*h ≤ s) :
    difference h u f ((n:ℂ)*h) = f ((n:ℂ)*h) := by
  rw [difference,e n a,← sub_one_mul,mul_div_cancel_left₀ _ (norm_pos_iff.mp hu)]

theorem shrink (hr : 0 < r) (hh : 0 < h) (lo : h ≤ r)
    (hm : 0 ≤ M) (hu : 0 < ‖u-1‖) (gap : 2*h ≤ r * ‖u-1‖)
    (hf : ∀ z : ℂ, ‖z‖ ≤ s → DifferentiableAt ℂ f z)
    (bound : ∀ z : ℂ, ‖z‖ ≤ s → ‖f z‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ s - 2*r) :
    DifferentiableAt ℂ (difference h u f) z ∧ ‖difference h u f z‖ ≤ M/2 := by
  have h1 : ‖z+h‖ ≤ s-r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_real,Real.norm_eq_abs,abs_of_pos hh]
    linarith
  have h2 : ‖z‖ ≤ s-r := by linarith
  have hs := (norm_nonneg _).trans h2
  constructor
  · have g : DifferentiableAt ℂ (fun w => f (w+h)) z :=
      (hf _ (by linarith : ‖z+h‖ ≤ s)).comp z
        (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w+(h:ℂ)) z)
    exact (g.sub (hf _ (by linarith))).div_const _
  have q := oscillation (f := f) (M := M) hr hs (by rwa [sub_add_cancel])
    (by rwa [sub_add_cancel]) h2 h1
  rw [add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos hh] at q
  rw [difference,norm_div,div_le_iff₀ hu]
  refine q.trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hr]
  linarith [mul_le_mul_of_nonneg_left gap hm]

end YMCS.MeshCauchy
