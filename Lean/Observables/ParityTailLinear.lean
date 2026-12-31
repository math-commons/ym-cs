import PureCompose
import ParityEarlyLift
/-!
# The actual Schur lift in the coordinates of the composite curl estimate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.Carry
open Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.HighForm.Series
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
variable {M N : Shape}

namespace Transport

def links (A : Fields M) : Row M := fun i => asSpace A i.1 i.2

def unpack : Row M →ₗ[ℝ] Fields M where
  toFun a c x i := a ((x,i),c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem low_rows {β : ℝ} {F : Field (Cells.fine l M) → ℝ} (B : Branch l M β τ F)
    (A : Fields M) :
    links (lowLift B A) = Pure.tangent B (links A) := by
  let v := links A
  have d : ∑ i : AngleSlot M, v i • Pure.unitSlot i = v := by
    ext i
    simp [Pure.unitSlot, Pi.single_apply, Finset.sum_apply, mul_ite]
  have a := congrArg ((YMCS.Curvature.Block.Route.lowMap B).toLinearMap.comp unpack) d
  rw [map_sum] at a
  simp only [map_smul] at a
  funext i
  have b := congrArg (fun y : Fields (Cells.fine l M) => y i.2 i.1.1 i.1.2) a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at b
  change _ = ∑ j, unrotated B i j * v j
  rw [← show ∑ j, v j * unrotated B i j = links (lowLift B A) i from b]
  exact sum_congr rfl fun j _ => mul_comm _ _

#print axioms low_rows
end Transport
end YMCS.Marked.XJ.Match.Compatible.Carry
end
