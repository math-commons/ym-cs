import ParityDriftPhase
/-!
# The full incoming phase coefficient on a signed cut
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
variable (F : Account d)

theorem jet_vanish (f : Field N → ℂ) : jet f 0 = 0 := by
  have z (t : ℝ) : Wilson.path (0:Fields N) t = 1 := by
    refine Eq.trans ?_ (Wilson.path_origin (0:Fields N))
    funext i
    have a : asSpace (0:Fields N) i = 0 := rfl
    rw [Wilson.path,Wilson.path,a,smul_zero,smul_zero]
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr
  intro t
  simp [Probe.second,z,two_mul]

theorem jetSum_zero : F.jetSum 0 = 0 := by
  simp [Account.jetSum,jet_vanish]

def Account.actual (m : d.Response) (B : d.Tangent) := m.H B + F.jetSum B

theorem measures (c : Tracks F J m) (live : 0 < p.t) (large : r.a ≤ d.scale) :
    MeasuresPhase J.a (F.actual m) := by
  intro V B h y
  obtain ⟨f,k,e⟩ := c V B h y
  let g (t : ℝ) := F.total (V t) - F.total 1
  refine ⟨fun t => f t + (g t).im,?_,?_⟩
  · simp only [Account.actual,jetSum_zero,add_zero,add_div]
    rw [add_sub_right_comm]
    exact k.add (account_limit F live large h)
  filter_upwards [e] with t i
  rw [cancel_ratio _ _ (F.total (V t)) (F.total 1)]
  unfold Account.reduced at i
  rw [i,turn_exp,← Complex.exp_add,Complex.ofReal_add,mul_add,add_mul]

#print axioms jet_vanish
#print axioms jetSum_zero
#print axioms measures
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
