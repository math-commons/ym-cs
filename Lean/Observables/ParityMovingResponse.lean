import ParityMovingOrigin
/-!
# The complete normalized direct term on the conditioned high law
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk


open YMCS.Degrees YMCS.MeanSeries
namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet YMCS.Curvature.Scales
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)

open YMCS.Marked.Rows YMCS.Occurrence

open Carry.Retained Torus.ParityClover.Bare
variable (u : AngleSlot s.M → ℝ)

open Response Carry ScoreRows
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
variable (c : v.Shared) (hu : Propagation.Box u)
    (realMarks : ∀ i U V, (s.φ i U).im = (s.φ i V).im)

open Torus.ParityClover Torus.ParityClover.Flow
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.WilsonLoop.Marked.Ray
variable {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0) {α : ℝ}
    {f g h : Fields (Cells.fine s.l s.M) → ℝ}
    (e : Phase.MeasuresPhase s.laws.a h)
    (b₀ : ReferenceLead (s.φ 0) f α) (b₁ : ReferenceLead (s.φ 1) g α)

def rayCumulant (α : ℝ) (h f g : Fields (Cells.fine s.l s.M) → ℝ) :=
  let W := law_colourForm s T
  let A := fun X => α * crossed T u f X
  let B := fun X => α * crossed T u g X
  let H := crossed T u h
  cov (cutLaw s) W (fun X => A X * B X) +
    cov (cutLaw s) (evenPart s T (s.φ 0)) (fun X => H X * B X) +
    cov (cutLaw s) (evenPart s T (s.φ 1)) (fun X => H X * A X)

include c hu old ht e b₀ b₁

set_option maxHeartbeats 1000000 in
theorem normalized_limit :
    Tendsto (v.normalizedRay u) (𝓝 0) (𝓝 (rayCumulant u T α h f g)) := by
  letI : IsProbabilityMeasure v.highLaw := gaussian_prob _ _
  have x := v.first_limit u hu old ht T 0 b₀
  have y := v.first_limit u hu old ht T 1 b₁
  have z := v.phase_limit u c hu old ht T e
  have p := v.high_limit u 0
  have q := v.high_limit u 1
  have k := (v.weight_limit u).imaginary
  have w : BoundedRay v.highLaw (v.weightRay u) (v.weightRay u 0) := k
  have a₀ := connected_limit x y z p q w (v.mean_limit u 0) (v.mean_limit u 1)
  rw [v.mean_origin u 0,v.mean_origin u 1,connected_cov x y z p q w,v.mark_origin u T 0,
    v.mark_origin u T 1,v.weight_origin u c T] at a₀
  refine a₀.trans_eq (congrArg nhds ?_)
  unfold rayCumulant
  dsimp only
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (drop_cov v 2 (law_colourForm s T)
        (fun X => α * crossed T u f X * (α * crossed T u g X)))
      (drop_cov v 2 (evenPart s T (s.φ 0))
        (fun X => crossed T u h X * (α * crossed T u g X))))
    (drop_cov v 2 (evenPart s T (s.φ 1))
      (fun X => crossed T u h X * (α * crossed T u f X)))

include realMarks in
theorem direct_second :
    Tendsto (fun t => (Probe.second (fun t : ℝ => v.directAt 6 (t • u)) t).im)
      (𝓝[≠] 0) (𝓝 (rayCumulant u T α h f g)) := by
  have y := (Complex.continuous_ofReal.tendsto _).comp
    (v.normalized_limit u c hu old ht T e b₀ b₁)
  have n : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  have d := second_factor (a:=fun t : ℝ => ((v.directAt 6 (t • u)).im:ℂ))
    (b:=fun _ => 0) (w:=1) y (by
      filter_upwards [n.eventually (Metric.closedBall_mem_nhds 0 s.p.room.live),
        Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one] with t a₀ b
      rw [sub_zero,one_mul,v.direct_factor u c hu realMarks (by simpa using b)
        (by simpa using a₀),Complex.ofReal_mul,Complex.ofReal_pow]
      rfl)
  have z (t : ℝ) : Probe.second (fun _ => 0) t = 0 := by simp [Probe.second]
  have w := (Complex.continuous_re.tendsto _).comp d
  simpa only [Function.comp_def,imag_second,z,sub_zero,one_mul,Complex.ofReal_re] using w

#print axioms normalized_limit
#print axioms direct_second
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
