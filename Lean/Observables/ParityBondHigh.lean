import ParityBondGrid
/-!
# Identifying the pair discrepancy in the full response integral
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

lemma Frame.origin_pair {f g : Frame r X z} (e : f = g) (m : g.Response) :
    (Frame.transfer e m).XY 0 = m.XY 0 := by subst g; rfl

namespace Passage
open Retained
variable (v : Passage r X z ρ) (T : v.Core) (y : RealBond v.first)

theorem signed_pair (Y : Modes l v.w.M) :
    Flow.evenPart (v.w.step v.d) T y.ψ Y = (jet y.ψ (v.high T Y)).re := by
  let s := v.w.step v.d
  have e : s.explore T y.ψ Y = fun t => y.ψ (Wilson.path (v.high T Y) t) := by
    funext t
    exact congrArg y.ψ (high_path (s:=s) T Y t)
  have b := jet_read (p:=p) y.valid.2 (has_gate s.move).pos
    (y.size.here (r.threshold_floor.trans v.w.start)) (Clover.path_tangent (v.high T Y))
  change Flow.evenPart s T y.ψ Y = _
  rw [Flow.evenPart,Flow.coefficient,e,(b.mono_left (nhdsGT_le_nhdsNE 0)).limUnder_eq]

#print axioms signed_pair
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
open YMCS.Curvature.Block YMCS.Degrees YMCS.SeriesGradient Retained
open Torus.WilsonLoop.Marked YMCS.AbsoluteComposition
variable (i j : Fin (A.h.n+1))

theorem centered_pair : (A.gaussState t ht q i).XY 0 = 0 := by
  induction i using Fin.induction with
  | zero =>
    obtain ⟨x,d⟩ := A.start_state t ht q
    rw [d]
    rfl
  | succ k _ =>
    rw [← Frame.origin_pair (t.join k.castSucc k.succ rfl)]
    unfold gaussState
    rw [t.local_next ht q k.castSucc k.succ rfl]
    exact (ResponseState.centered _ _).1

theorem pair_high (Y : t.High i) :
    (t.signed q i).XY Y - (A.centeredFree t ht q i).XY Y =
      A.pairAt t ht q i ((t.edge i).high (t.pairCores q i) Y) := by
  rw [pairAt,pairGap,A.centered_pair t ht q i,sub_zero]
  exact congrArg (· - (A.centeredFree t ht q i).XY Y)
    ((t.edge i).signed_pair (t.pairCores q i) (t.priorBond i) Y)

#print axioms centered_pair
#print axioms pair_high
end Aligned
end YMCS.Torus.ParityClover.Grid
end
