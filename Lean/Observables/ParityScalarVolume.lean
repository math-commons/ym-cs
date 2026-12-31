import ParityFieldWilson
import ParityTailGrid
/-!
# The number of root indices and the phase bound on a physical history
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
open Torus.ParityClover Torus.ParityClover.Bare Torus.ParityClover.Flow
open YMCS.Curvature.Scales YMCS.Degrees Retained Real
namespace Scalar
variable {B : ℝ}

theorem root_count (t : Linked r X ρ initial h)
    (geom : ∀ c : Axis, (((t.frame 0).grid c).val:ℝ) = B * (t.frame 0).scale)
    (i : Fin (h.n+1)) :
    (Fintype.card (RootIndex l (t.edge i).w.M):ℝ) ≤ 6*B^3*(t.edge i).w.β^3 := by
  let f (j : RootIndex l (t.edge i).w.M) := (Slice.flag j, home l (t.edge i).w.M j)
  have a : Function.Injective f := by
    intro j k e
    exact Slice.home_inj j k (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have b := Fintype.card_le_of_injective _ a
  change _ ≤ Fintype.card (Slice.Flag × Site (t.edge i).first.grid) at b
  rw [t.before i,Fintype.card_prod] at b
  have size (N : Shape) : Fintype.card (Site N) = ∏ c, (N c).val := by
    simp only [Site,Fintype.card_pi,ZMod.card]
  rw [size] at b
  have o := Nat.cast_le (α:=ℝ) |>.mpr b
  refine o.trans_eq ?_
  change _ = 6*B^3*(t.system i).β^3
  rw [t.frame_β]
  simp only [Nat.cast_mul,Nat.cast_prod,fun c => t.lengths_scale c (geom c) i i.isLt.le,
    Finset.prod_const,card_univ,Axis,Fintype.card_fin,Slice.Flag,
    Fintype.card_sum,Fintype.card_unit]
  norm_num
  ring

def cap (p : Setup l τ 1) (B : ℝ) := 6*B^3 * (2 * |anchorCap p|)

theorem phase_bound (v : Passage r X z ρ)
    (cnt : (Fintype.card (RootIndex l v.w.M):ℝ) ≤ 6*B^3*v.w.β^3) :
    phaseCap (v.w.step v.d) ≤ cap p B * v.w.β^4 := by
  have le : 1 + v.w.F ≤ 2 * v.w.β := by
    linarith only [v.w.mono, r.threshold_one.trans v.w.start]
  change (Fintype.card (RootIndex l v.w.M):ℝ) * ((1 + v.w.F) * anchorCap p) ≤ _
  have u := v.w.fp
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_abs_self _) (by positivity)) (by positivity)).trans ?_
  refine (mul_le_mul cnt (mul_le_mul_of_nonneg_right le (abs_nonneg _))
    (by positivity) ((by positivity : (0:ℝ) ≤ Fintype.card (RootIndex l v.w.M)).trans cnt)).trans_eq ?_
  unfold cap
  ring

#print axioms root_count
#print axioms phase_bound
end Scalar
end YMCS.Marked.XJ.Match.Compatible.Carry
end
