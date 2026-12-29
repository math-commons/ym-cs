import LoopTimeTileSpectator
/-!
# The transverse transport cost of a straight winding is a single rectangle
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

open scoped Matrix.Norms.L2Operator

lemma round_trip (i : Axis) (x : Site N) : reach i x (N i).val = x := by
  have h := (wind x i).closed
  change (links _).endAt x (forward i (N i).val) = x at h
  rw [Links.endAt,forward_shift] at h
  exact h

lemma wind_hol (i : Axis) (U : Field N) (x : Site N) :
    (wind x i).hol U = run i U x (N i).val := rfl

lemma wind_on (a : i ≠ k) (x : Site N) : On k x (wind x i).value := by
  intro U V h
  rw [Contour.value,Contour.value,wind_hol,wind_hol,run_trans a U V x h]

def jump (i j : Axis) (x : Site N) (s : ℕ) (U : Field N) :=
  (wind x i).value U - (wind (reach j x s) i).value U

lemma jump_on (a : i ≠ k) (b : j ≠ k) (x : Site N) (s : ℕ) :
    On k x (jump i j x s) := by
  intro U V h
  rw [jump,jump,wind_on a x U V h,
    wind_on a (reach j x s) U V (fun y r z => h y r (z.trans (other b x s)))]

lemma jump_cont (i j : Axis) (x : Site N) (s : ℕ) :
    Continuous (jump i j x s) := (Contour.continuous _).sub (Contour.continuous _)

theorem jump_sq (i j : Axis) (x : Site N) (s : ℕ) (U : Field N) :
    ‖jump i j x s U‖^2 ≤ 2 * (1 - ((rectangle x i j (N i).val s).value U).re) := by
  let A := (wind x i).hol U
  let B := (wind (reach j x s) i).hol U
  let R := rectangle x i j (N i).val s
  let g := run j U x s
  have h : R.hol U = A * (g * B * g⁻¹)⁻¹ := by
    unfold R A B
    rw [rect,round_trip,wind_hol,wind_hol]
    unfold g
    group
  have q : op.d A (g * B * g⁻¹) = op.d (R.hol U) 1 := by
    rw [← op.right (g * B * g⁻¹)⁻¹,h,mul_inv_cancel]
  have r : ‖A.val - (g * B * g⁻¹).val‖ = ‖(R.hol U).val - 1‖ := q
  have y := half_trace_diff A (g * B * g⁻¹)
  rw [r,show (g * B * g⁻¹).val.trace = B.val.trace from conjugated_trace _ _] at y
  rw [Contour.half,← wilson_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) y 2

end Tile

#print axioms Tile.round_trip
#print axioms Tile.wind_hol
#print axioms Tile.wind_on
#print axioms Tile.jump_on
#print axioms Tile.jump_cont
#print axioms Tile.jump_sq

end YMCS.Torus.WilsonLoop.Time
