import ParityPhaseGerm
import ParitySchurPath
/-!
# The leading phase after removal of local fluctuation logarithms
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

def Tracks (F : Account d) (J : Laws d.grid) (m : d.Response) : Prop :=
  ∀ (V : ℝ → Field d.grid) (A : Fields d.grid), atIdentity V (vel (asSpace A)) →
    FieldAt V 0 → ∃ f : ℝ → ℝ,
      Tendsto (fun t => f t / t^2) (𝓝[≠] 0) (𝓝 (m.H A - m.H 0)) ∧
      ∀ᶠ t in 𝓝[≠] 0, F.reduced J (V t) / F.reduced J 1 =
        Complex.exp (2 * (f t:ℂ) * Complex.I)

lemma turn_div (x y : ℂ) : phaseOf (x / y) = phaseOf x / phaseOf y := by
  unfold Torus.ParityClover.Bare.turn
  rw [map_div₀,div_div_div_comm]

lemma start_phase (β : ℝ) (U : Field N) :
    phaseOf ((Laws.start N β 1).a U) = phaseOf (Torus.determinant 1 U) := by
  change phaseOf ((Torus.gauge β U:ℂ) * _) = _
  have a : Torus.gauge β U ≠ 0 := (Real.exp_pos _).ne'
  rw [turn_mul,Torus.ParityClover.Bare.turn,Complex.conj_ofReal,div_self (by exact_mod_cast a),
    one_mul]

theorem start (pos : 0 < d.scale) (e : m.H = Wilson.quadratic d.grid) :
    Tracks (Account.empty d pos) (Laws.start d.grid d.scale 1) m := by
  intro V A h u
  have z := zero_of_jet h
  have b : chart V 0 = 0 := by funext i; rw [chart,z,Germ.coord_one];rfl
  refine ⟨fun t => Wilson.phase (chart V t), ?_, ?_⟩
  · have y : Wilson.quadratic d.grid 0 = 0 := by simp [Wilson.quadratic]
    rw [e,y,sub_zero]
    exact moving_phase h u
  have a : ContinuousAt (fun t => Wilson.ratio (chart V t)) 0 := by
    refine ContinuousAt.comp (f:=chart V) (g:=Wilson.ratio) (x:=(0:ℝ)) ?_ ?_
    · rw [b]; exact Wilson.ratio_smooth.continuousAt
    exact continuousAt_pi.mpr fun i => continuousAt_pi.mp
      (continuousAt_pi.mp (u.coordinates z).continuousAt i.1) i.2
  have c := a.eventually_ne (by rw [b,Wilson.ratio_zero];exact one_ne_zero)
  filter_upwards [(u.back z).filter_mono nhdsWithin_le_nhds,c.filter_mono nhdsWithin_le_nhds]
    with t k ne
  have g : Wilson.ratio (chart V t) = Torus.determinant 1 (V t) /
      Torus.determinant 1 (1:Field d.grid) := by
    change Torus.determinant 1 (Vacuum.lift (Vacuum.coord (V t))) / _ = _
    rw [k]
  simp only [Account.reduced,Account.empty,Account.total,sum_const_zero,neg_zero,
    Complex.exp_zero,start_phase]
  have w : phaseOf 1 = 1 := by simp [Torus.ParityClover.Bare.turn]
  rw [w,mul_one,mul_one,← turn_div,← g,Wilson.phase,← turn_exp,Complex.exp_log ne]

#print axioms turn_div
#print axioms start_phase
#print axioms start
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
