import ParityMixedUpdate
/-!
# The imaginary part is independent of the real reference subtracted

The propagated reference for the connected pair need not be the real
part of the signed bond. Its imaginary part vanishes identically.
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
open Retained Torus.WilsonLoop.Marked
variable {D : Frame r X z} (k : Option (Fin 2))

def mixedEntry {Ω : Type} (u : ResponseFields Ω) (k : Option (Fin 2)) : Ω → ℝ :=
  match k with
  | some i => if i = 0 then u.HX else u.HY
  | none => u.HXY

namespace Linked
variable (t : Linked r X ρ initial h) (q : t.Readings) (j : Fin (h.n+1)) (Y : t.High j)
open Flow YMCS.Curvature.Jet

theorem signed_mixed :
    mixedEntry (t.signed q j) k Y =
      (jet ((t.edge j).first.insertion k) ((t.edge j).high (t.pairCores q j) Y)).im := by
  let v := t.edge j
  let T := t.pairCores q j
  have a := Frame.read_insertion (D:=v.first) k (has_gate (t.system j).move).pos
    v.w.start (Clover.path_tangent (v.high T Y))
  apply tendsto_nhds_unique _ ((Complex.continuous_im.tendsto _).comp
    (a.mono_left (nhdsGT_le_nhdsNE 0)))
  cases k with
  | some i =>
    have b := variation_jet (s:=t.system j) T Y (q j) i ((t.onInput j).re i)
    fin_cases i <;> exact b
  | none =>
    have b := bond_jet (s:=t.system j) T (q j).differenceMean Y
    apply ((Complex.continuous_im.tendsto _).comp b).congr
    intro u
    apply Probe.same_second
    intro x
    exact (Complex.sub_im _ _).trans (sub_eq_self.mpr ((t.priorBond j).real _))

#print axioms signed_mixed
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
