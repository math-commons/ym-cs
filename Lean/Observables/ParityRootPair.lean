import ParityRootMark
/-!
# The reference clovers and their real connected insertion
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

open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData ScoreRows.Propagation
open Retained
variable {γ D : ℝ} (v : Passage r X z ρ) (T : v.Core)
variable (s : Spatial p γ D)

lemma weight_ge {B : ℝ} (h : 0 ≤ B) : B ≤ Carry.weight B :=
  le_mul_of_one_le_left h (by nlinarith [one_le_exp (show (0:ℝ) ≤ 8 by norm_num)])

include s

theorem single (a : Reference v.first) (j : Fin 2) :
    Signs.Test (Flow.evenPart (v.w.step v.d) T (a.φ j)) (testCost p D r.K v.w.x) := by
  have h := (r.leaf_pos v.w.hz v.w.start).le
  exact test_mark v T s (a.regular j).2
    ((a.size j).here (r.threshold_floor.trans v.w.start)) h
    ((weight_ge h).trans (r.leaf_size v.w.hz v.w.floor))

theorem connected (a : RealBond v.first) :
    Signs.Test (Flow.evenPart (v.w.step v.d) T a.ψ) (testCost p D r.budget v.w.x) := by
  have h := (r.bond_pos v.w.hz v.w.start).le
  have g := units_pos v.w.hz v.w.fp
  refine test_mark v T s a.valid.2 (a.size.here (r.threshold_floor.trans v.w.start)) h
    ((weight_ge h).trans ((r.bond_size v.w.hz v.w.floor).trans ?_))
  exact mul_le_of_le_one_right (mul_nonneg r.budget_pos.le g.le)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg (by norm_num) r.decay.le) v.w.xp.le)))

#print axioms single
#print axioms connected
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
