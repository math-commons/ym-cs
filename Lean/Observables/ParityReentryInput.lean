import ParityReentryJets
/-!
# Recover the actual complex fields from the signed response entries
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
variable {F G : Frame r X z}
namespace Linked
variable (t : Linked r X ρ initial h)
    (q : t.Readings) (j : Fin (h.n+1)) (Y : t.High j)
open Torus.ParityClover.Flow

theorem read_input (eq : (t.priorBond j).exactOn) :
    let u := t.signed q j
    ReentryData (t.edge j).w.J.a (t.edge j).d.φ (t.edge j).d.ψ
      ((t.edge j).high (t.pairCores q j) Y)
      (u.H Y) (u.XY Y) (u.HX Y) (u.HY Y) (u.HXY Y) := by
  let T := t.pairCores q j
  let v := (q j).realMean
  refine ⟨density_near (s:=t.system j) T v Y,phase_limit (s:=t.system j) T v Y,?_,?_⟩
  · intro i
    have e := variation_jet (s:=t.system j) T Y (q j) i ((t.onInput j).re i)
    fin_cases i <;> exact e
  apply full_bond_jet (s:=t.system j) T Y (q j)
  filter_upwards [near_chart (p:=p) (has_gate (t.system j).move)] with U hU
  exact eq U hU

#print axioms read_input
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
