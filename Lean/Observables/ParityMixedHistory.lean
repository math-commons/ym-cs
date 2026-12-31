import ParityMixedGrid
/-!
# All earlier cuts contributing to a given high signal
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

lemma Frame.origin_triple {f g : Frame r X z} (e : f = g) (m : g.Response) :
    (Frame.transfer e m).HXY 0 = m.HXY 0 := by subst g; rfl

#print axioms Frame.origin_triple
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
variable (k : Option (Fin 2))
open YMCS.Curvature.Jet

theorem centered_triple : (A.gaussState t ht q i).HXY 0 = 0 := by
  induction i using Fin.induction with
  | zero =>
    obtain ⟨x,d⟩ := A.start_state t ht q
    rw [d]
    rfl
  | succ o _ =>
    rw [← Frame.origin_triple (t.join o.castSucc o.succ rfl)]
    unfold gaussState
    rw [t.local_next ht q o.castSucc o.succ rfl]
    exact (ResponseState.centered _ _).2

theorem mixed_high (Y : t.High i) :
    mixedEntry (t.signed q i) k Y - mixedEntry (A.centeredFree t ht q i) k Y =
      A.mixedAt t ht q i k ((t.edge i).high (t.pairCores q i) Y) := by
  rw [t.signed_mixed k q i Y,mixedAt,mixedGap]
  apply congrArg (_ - ·)
  cases k with
  | some a => fin_cases a <;> rw [mul_sub] <;> rfl
  | none =>
    change _ = (A.markScale t)^2 * (_ - (A.gaussState t ht q i).HXY 0)
    rw [A.centered_triple t ht q i,sub_zero]
    rfl

theorem mixed_next (n : i.val + 1 = j.val) (B : (t.edge j).first.Tangent) :
    let C := Frame.pullTangent (t.join i j n) B
    A.mixedAt t ht q j k B = A.mixedAt t ht q i k (lowLift (t.edge i).w.D C) +
      A.mixedTerm t ht q i k C := by
  unfold mixedAt gaussState
  rw [mixed_move k (t.join i j n),t.local_next ht q i j n]
  exact (t.edge i).mixed_update k (t.pairCores q i) ht _ _ _ (A.quadratic_states t ht q i)

theorem mixed_sum (Y : t.High j) (x : t.LiftedFields) (e : A.testsPair t q j Y x) :
    mixedEntry (t.signed q j) k Y - mixedEntry (A.centeredFree t ht q j) k Y =
      ∑ i ∈ Finset.Iio j, A.mixedTerm t ht q i k (t.exitAt i x) := by
  rw [A.mixed_high t ht q j k Y]
  exact t.lifted_sum (fun i => A.mixedAt t ht q i k) (fun i => A.mixedTerm t ht q i k)
    (A.mixed_start t ht q k) (fun i j => A.mixed_next t ht q i j k) j _ x e

#print axioms centered_triple
#print axioms mixed_high
#print axioms mixed_next
#print axioms mixed_sum
end Aligned
end YMCS.Torus.ParityClover.Grid
end
