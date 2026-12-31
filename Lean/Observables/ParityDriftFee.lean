import ParityDriftGlobal
import ParityBondSize
/-!
# Price of the generated one-mark quadratic before separating the phase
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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation Retained
namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ)
    (u : AngleSlot v.w.M → ℝ)
    {f g : v.first.Tangent → ℝ}
open Phase YMCS.Curvature.Jet.Response
variable (a : Reference v.first) (m : v.first.Response)
    (b : Paired a m α) (y : RealBond v.first)
    (q : (v.w.splitTests v.d a y).Terms) (shared : q.Shared)
    (F : Account v.first) (tracks : Phase.Tracks F v.w.J m) (e : m.Quadratic) (i : Fin 2)
open YMCS.Degrees YMCS.SeriesGradient
open PairStep.Inherited.Resolution

open YMCS.MeanSeries

include ht in
theorem generated_angular :
    let s := v.w.step v.d
    ∃ D : Series (AngleSlot v.w.M), ‖degreePart 2 D‖ ≤ s.fee (s.w i) ∧
    ∀ A : v.last.Tangent, Retained.jet (v.generated (some i)) A =
      evaluateReal (degreePart 2 D) (direction p.t A) := by
  let s := v.w.step v.d
  obtain ⟨D,b,k⟩ := s.fee_paid s.valid s.wp s.chart i
  refine ⟨D,(SpatialCost.boundNorm _ _).trans ((select_bound _ (· = 2) _).trans b),fun A => ?_⟩
  obtain ⟨u,c,g⟩ := normalize_box (Retained.direction p.t A)
  let t := ‖Retained.direction p.t A‖
  have r₀ : t • coarse s u = A := by
    erw [← coarse_smul,show t • u = Retained.direction s.p.t A from g,coarse_direction]
  have d : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  have j : (fun t => v.generated (some i) (Wilson.path (coarse s u) t)) =ᶠ[𝓝 0]
      Degrees.ray u D := by
    filter_upwards [d.eventually (Metric.closedBall_mem_nhds 0 p.room.live)] with x h
    have a : ‖x • u‖ ≤ p.c := by simpa using h
    erw [coarse_path s u x,on_ray u D x (unit_box (a.trans (chart_small p).le))]
    exact (k _ a _).symm
  have q₀ := ((Probe.series_second D u c).congr' (probe_germ j).symm).limUnder_eq
  rw [ray_unrestricted,one_smul] at q₀
  have y : Retained.jet (v.generated (some i)) (coarse s u) = evaluateReal (degreePart 2 D) u := q₀
  have r₁ := at_degree D u 2 t
  erw [show t • u = direction p.t A from g] at r₁
  exact (congrArg (Retained.jet (v.generated (some i))) r₀.symm).trans
    ((v.generated_scale ht i (coarse s u) t).trans (by rw [y]; exact r₁.symm))

include ht in
theorem generated_cost (A : v.last.Tangent) :
    |(Retained.jet (v.generated (some i)) A).im| ≤
      ‖direction p.t A‖^2 * (r.K * correctionPrice p * v.w.x^3) := by
  let s := v.w.step v.d
  obtain ⟨D,d,z⟩ := v.generated_angular ht i
  rw [z]
  refine (Complex.abs_im_le_norm _).trans ((part_bound D _ 2).trans
    (mul_le_mul_of_nonneg_left (d.trans ?_) (sq_nonneg _)))
  have fp := v.w.fp
  change s.w i * (correctionPrice p / v.w.F) ≤ _
  refine (mul_le_mul_of_nonneg_right (v.w.leaf_price v.d i)
    (div_nonneg (Carry.correction_pos _).le fp.le)).trans_eq ?_
  unfold units Layer.x
  field_simp

#print axioms generated_angular
#print axioms generated_cost
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
