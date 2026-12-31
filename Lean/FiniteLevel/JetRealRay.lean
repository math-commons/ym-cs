import JetPulseRead
/-!
# Reality of every high-field coefficient of a real increment

Subtraction of a possibly complex constant is harmless. Along any
real ray the value at zero vanishes, and each successive remainder
after division by the ray parameter is real off zero.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.Occurrence YMCS.Degrees YMCS.Evaluation
open Slice.BoundMarks (Live)
variable {l : ℕ+} {M : Shape} {J : Type} {m H ε r : ℝ}

variable (s : Scale l m H) (ε : ℝ) (T : TwoFields.Mixed l M J)
open TwoFields (high low)


variable (X : Modes l M) (hu : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1)
  (h : ∀ z : ℝ, |z| ≤ 1 → (BoundMarks.value s ε (z • X) 0 T).im = 0)

include hu h in
theorem piece_real (n : ℕ) : (piece s ε 0 T (n+1) X).im = 0 := by
  have hx : ∀ j, ‖(0 : J → ℂ) j‖ ≤ 1 := by intro j; simp
  have read (d : ℕ) (e : ∀ᶠ z : ℝ in 𝓝[≠] 0, (Ray.tail s ε 0 T X d z).im = 0) :
      (piece s ε 0 T d X).im = 0 := by
    have v : Tendsto (fun z => (Ray.tail s ε 0 T X d z).im) (𝓝 0)
        (𝓝 (piece s ε 0 T d X).im) :=
      (Complex.continuous_im.tendsto _).comp (Ray.limit s ε 0 T X hx hu d)
    exact tendsto_nhds_unique (v.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
      (tendsto_const_nhds.congr' (e.mono fun _ t => t.symm))
  have small : ∀ᶠ z : ℝ in 𝓝[≠] 0, |z| ≤ 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz
    simpa using hz
  have e : ∀ᶠ z : ℝ in 𝓝[≠] 0, (Ray.tail s ε 0 T X (n+1) z).im = 0 := by
    induction n with
    | zero =>
      filter_upwards [self_mem_nhdsWithin,small] with z hz b
      have t := h z b
      rw [Ray.eval,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at t
      exact (mul_eq_zero.mp t).resolve_left hz
    | succ n ih =>
      have y := read (n+1) ih
      filter_upwards [self_mem_nhdsWithin,small,ih] with z hz b t
      rw [Ray.split s ε 0 T X hx hu (n+1) b,Complex.add_im,y,zero_add,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at t
      exact (mul_eq_zero.mp t).resolve_left hz
  exact read _ e

#print axioms piece_real
end YMCS.Torus.WilsonLoop.Marked.Ball
end
