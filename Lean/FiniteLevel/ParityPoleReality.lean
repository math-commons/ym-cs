import ParityCommonLog
import RayOrders
/-!
# Reality of each homogeneous coefficient of the classical part

A ray in a closed unit box lies in the open ball for sufficiently small
parameters. The coefficient limit is evaluated at the original, possibly
boundary, point of the box.
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Degrees YMCS.SeriesGradient ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.RootCount YMCS.Vertices Comparison
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {m H ξ t z : ℝ} {s : Scale l m H}
    {x : Slot l M → ℝ} {k j : ℤ} {G : JointSource l M}

private theorem homogeneous_im {I : Type} (u : I → ℝ) (b : ∀ i, |u i| ≤ 1)
    (F : Series I) (r : ∀ᶠ a : ℝ in 𝓝[≠] 0, (Degrees.ray u F a).im = 0)
    (d : ℕ) : (evaluate (unitPoint u b) (degreePart d F)).im = 0 := by
  have small : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| ≤ 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with a ha
    simpa using ha
  have step (n : ℕ)
      (e : ∀ᶠ a : ℝ in 𝓝[≠] 0, (Degrees.ray u (fromDegree n F) a).im = 0) :
      (Degrees.ray u (degreePart n F) 1).im = 0 := by
    have err := ray_error (d:=n) u b (F:=fromDegree (n+1) F)
      (fun _ h => low_zero _ _ h)
    have lim := (Complex.continuous_im.tendsto _).comp err
    apply neg_eq_zero.mp
    refine (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) lim :
      -(Degrees.ray u (degreePart n F) 1).im = (0:ℂ).im)
    filter_upwards [small,e,self_mem_nhdsWithin] with a ha h h₀
    have nz : a ≠ 0 := h₀
    rw [split_ray u b F n ha,part_ray,Complex.add_im,← Complex.ofReal_pow,
      Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero] at h
    change _ = (evaluateReal _ _ / (a:ℂ)^n).im
    rw [eval_eq _ _ (Degrees.inside u b ha),← on_ray,← Complex.ofReal_pow,Complex.div_ofReal_im]
    apply (eq_div_iff (pow_ne_zero n nz)).mpr
    linarith
  have tail (n : ℕ) : ∀ᶠ a : ℝ in 𝓝[≠] 0, (Degrees.ray u (fromDegree n F) a).im = 0 := by
    induction n with
    | zero => simpa only [Degrees.whole] using r
    | succ n ih =>
      have y := step n ih
      filter_upwards [small,ih] with a ha h
      rw [split_ray u b F n ha,part_ray,Complex.add_im,← Complex.ofReal_pow,
        Complex.mul_im,Complex.ofReal_im,y,mul_zero,zero_mul,add_zero,zero_add] at h
      exact h
  rw [← Degrees.unit u b]
  exact step d (tail d)

theorem Common.pole_real (h : Common B t z k j G)
    (a : TwoFields.Anchors s (TwoFields.corners l M) ξ G)
    (hx : Propagation.Box x) (d : ℕ) :
    (evaluate (unitPoint x hx) (degreePart d (polePart (cut G)))).im = 0 := by
  apply homogeneous_im x hx
  have c : Continuous (fun v : ℝ => v • x) := continuous_id.smul continuous_const
  have small : ∀ᶠ v : ℝ in 𝓝 0, ‖v • x‖ < 1 :=
    c.continuousAt.norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [mem_nhdsWithin_of_mem_nhds small] with v hv
  have e := h.log_im a 1 hv
  have b := unit_box hv.le
  rw [val_eq _ b,val_eq _ b,← evaluation,← evaluation,separate_zero,separate] at e
  rw [on_ray x _ v b]
  simpa using e

#print axioms Common.pole_real

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
