import ParityPhaseTransfer
import ParityGaugeJet
import ParityReentryPhase
/-!
# Reading the phases of the high probes without a logarithm branch assumption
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
namespace Phase
open scoped ContDiff
open Torus.Vacuum.Germ Torus.WilsonLoop.Marked.Ball.Slot
local notation "phaseOf" => Torus.ParityClover.Bare.turn
variable {V : ℝ → Field N} {A : Fields N}
variable {d : Frame r X z} {J : Laws d.grid} {m : d.Response}
open Retained Flow
variable (F : Account d) (B : Fields d.grid)

def Account.jetSum (F : Account d) (B : Fields d.grid) :=
  ∑ y, (Retained.jet (F.field y) B).im

theorem total_limit (live : 0 < p.t) (large : r.a ≤ d.scale) :
    Tendsto (fun t : ℝ => (F.total (Wilson.path B t) - F.total 1).im / t^2)
      (𝓝[≠] 0) (𝓝 (F.jetSum B)) := by
  simp only [Account.total,← Finset.sum_sub_distrib,Complex.im_sum,Finset.sum_div]
  refine tendsto_finsetSum _ (fun y _ => ?_)
  have u := F.localCost y
  obtain ⟨b,D,_,e⟩ := u.rated large
  rw [jet_eq live p.room.live (chart_small p).le u.fixed e]
  have q := chart_jet live p.room.live (chart_small p).le u.fixed e (Clover.path_tangent B)
  simpa only [Function.comp_def,← Complex.ofReal_pow,Complex.div_ofReal_im] using (Complex.continuous_im.tendsto _).comp q

lemma cancel_ratio (x y : ℂ) (a b : ℂ) :
    x / y = x * phaseOf (Complex.exp (-a)) / (y * phaseOf (Complex.exp (-b))) *
      phaseOf (Complex.exp (a-b)) := by
  rw [mul_div_mul_comm,← turn_div,mul_assoc,← turn_mul,← Complex.exp_sub,← Complex.exp_add,
    show -a - -b + (a-b) = 0 by ring,Complex.exp_zero]
  simp [Torus.ParityClover.Bare.turn]

lemma read_small (x : ℝ) (b : |x| ≤ 1) :
    (Complex.exp (2 * (x:ℂ) * Complex.I)).arg / 2 = x := by
  have h := Bare.read_arg (z:=(x:ℂ)*Complex.I) (by simpa)
  simpa using h

lemma small_second (f : ℝ → ℝ) (x : ℝ)
    (a : Tendsto (fun t => f t / t^2) (𝓝[≠] 0) (𝓝 x)) :
    ∀ᶠ t in 𝓝[≠] 0, |f t| ≤ 1 := by
  have b : Tendsto (fun t : ℝ => t^2) (𝓝[≠] 0) (𝓝 0) := by
    have y : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using y.pow 2
  have k := (a.mul b).abs
  rw [mul_zero,abs_zero] at k
  filter_upwards [k.eventually (ge_mem_nhds zero_lt_one),self_mem_nhdsWithin] with t h ht
  have n : t ≠ 0 := ht
  simpa only [div_mul_cancel₀ _ (pow_ne_zero 2 n)] using h

#print axioms total_limit
#print axioms cancel_ratio
#print axioms small_second
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
