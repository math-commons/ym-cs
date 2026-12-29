import LoopMarkedRayRead

/-!
# Normalized SU(2) trace at the identity from the first derivative alone
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ray
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
open Slice.BoundMarks (Live)
open YMCS.Degrees YMCS.Occurrence
variable {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (ε : ℝ) (x : J → ℂ) (T : TwoFields.Mixed l M J) (X : Modes l M)
variable (hx : disk x) (hu : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1)
open Prediction

lemma traced (g : SU) : g.val.trace / 2 - 1 = -((defect g:ℝ):ℂ) := by
  have z : (g.val.trace.re : ℂ) = g.val.trace := by
    rw [Complex.re_eq_add_conj,← Complex.star_def,real_trace]
    ring
  unfold defect
  push_cast
  rw [z]
  ring

lemma second {g : ℝ → SU} {v : Colour.Triple}
    (h : Jet (fun t => (g t).val) (Colour.lie v)) :
    Tendsto (fun z : ℝ => ((g z).val.trace / 2 - 1) / (z:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (-(Colour.lie v).det / 2)) := by
  have k := Vacuum.variation h
  have y : (∑ i, Complex.normSq (color (Colour.lie v) i)) = ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Colour.lie,color_algebra,Complex.normSq_ofReal,pow_two]
  rw [y] at k
  rw [Colour.measure]
  refine Tendsto.congr' ?_ (((Complex.continuous_ofReal.continuousAt.tendsto.comp k).neg).div_const 2)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have nz : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  rw [traced,Function.comp_apply]
  push_cast
  field_simp

include hx hu in
theorem read_trace {r : ℝ} (a : X ∈ Gibbs.box (Free l M) r)
    {F : Modes l M → SU} {v : Colour.Triple}
    (eq : ∀ Y ∈ Gibbs.box (Free l M) r,
      BoundMarks.value s ε Y x T = (F Y).val.trace/2 - 1)
    (h : Jet (fun z => (F (z • X)).val) (Colour.lie v)) :
    piece s ε x T 1 X = 0 ∧ piece s ε x T 2 X = -(Colour.lie v).det / 2 := by
  apply through_two s ε x T X hx hu
  refine (second (g:=fun z => F (z • X)) h).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz
  rw [eq _ (ball_scale X a (by simpa using hz))]

#print axioms traced
#print axioms second
#print axioms read_trace
end YMCS.Torus.WilsonLoop.Marked.Ray

