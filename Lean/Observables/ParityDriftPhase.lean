import ParityPhaseCoefficient
/-!
# Reading a phase to second order on arbitrary analytic paths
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

def AngleLimit (p : ℝ → ℂ) (x : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Tendsto (fun t => f t / t^2) (𝓝[≠] 0) (𝓝 x) ∧
    ∀ᶠ t in 𝓝[≠] 0, p t = Complex.exp (2 * (f t:ℂ) * Complex.I)

theorem AngleLimit.ratio {p q r : ℝ → ℂ} {x y : ℝ} (a : AngleLimit p x) (b : AngleLimit q y)
    (c : ∀ᶠ t in 𝓝[≠] 0, r t = p t / q t) : AngleLimit r (x-y) := by
  obtain ⟨f,k,u⟩ := a
  obtain ⟨g,l,v⟩ := b
  refine ⟨fun t => f t - g t,?_,?_⟩
  · simp only [sub_div]
    exact k.sub l
  filter_upwards [u,v,c] with t h j e
  rw [e,h,j,← Complex.exp_sub,← sub_mul,← mul_sub,Complex.ofReal_sub]

theorem AngleLimit.unique {p : ℝ → ℂ} {x y : ℝ} (a : AngleLimit p x) (b : AngleLimit p y) :
    x = y := by
  obtain ⟨f,k,u⟩ := a
  obtain ⟨g,l,v⟩ := b
  apply tendsto_nhds_unique k
  apply l.congr'
  filter_upwards [u,v,small_second f x k,small_second g y l] with t h j e w
  rw [← read_small (f t) e,← read_small (g t) w,← h,← j]

def MeasuresPhase (D : Field N → ℂ) (f : Fields N → ℝ) :=
  ∀ (V : ℝ → Field N) (A : Fields N), atIdentity V (vel (asSpace A)) → FieldAt V 0 →
    AngleLimit (fun t => phaseOf (D (V t)) / phaseOf (D 1)) (f A - f 0)

theorem account_limit (F : Account d) (live : 0 < p.t) (large : r.a ≤ d.scale)
    {V : ℝ → Field d.grid} {B : Fields d.grid} (c : atIdentity V (vel (asSpace B))) :
    Tendsto (fun t : ℝ => (F.total (V t) - F.total 1).im / t^2)
      (𝓝[≠] 0) (𝓝 (F.jetSum B)) := by
  simp only [Account.total,← Finset.sum_sub_distrib,Complex.im_sum,Finset.sum_div]
  refine tendsto_finsetSum _ (fun y _ => ?_)
  have u := F.localCost y
  obtain ⟨b,D,_,e⟩ := u.rated large
  rw [jet_eq live p.room.live (chart_small p).le u.fixed e]
  have q := chart_jet live p.room.live (chart_small p).le u.fixed e c
  simpa only [Function.comp_def,← Complex.ofReal_pow,Complex.div_ofReal_im] using
    (Complex.continuous_im.tendsto _).comp q

#print axioms AngleLimit.ratio
#print axioms AngleLimit.unique
#print axioms account_limit
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
