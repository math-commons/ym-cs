import LevelOrbitStep
/-!
# Local costs for partially replaced fields
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Orbit
open Higher Tent
variable {z z' : Fin 4 → Config M}
variable {U V W Y : Field M} {G : Dens M} {ρ : ℝ} {k n : ℕ}
variable {F : Field M → ℝ} {I : Laws M} {g : Frames M} {q d : ℝ}
def patch (U V : Field M) (s : Finset (Site M)) : Field M :=
  fun e => if e.1 ∈ s then V e else U e

lemma patch_small (u : Small r U) (v : Small r V) (s : Finset (Site M)) :
    Small r (patch U V s) := by
  intro e
  unfold patch
  split
  · exact v _
  · exact u _

def bill (U V : Field M) (o : Site M) (t : ℝ) :=
  ∑ e : Site M × Axis, exp (-(t/2)*dist (locate o) (locate e.1)) *
    op.d (U e) (V e)^2

lemma bill_nn (U V : Field M) (o : Site M) (t : ℝ) : 0 ≤ bill U V o t :=
  sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem sum_bill (ht : 0 < t) (U V : Field M) :
    ∑ o, bill U V o t ≤ Mixed.volume (t/2)*Spread.square U V := by
  unfold bill Spread.square
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun e _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (YMCS.Peak.Lattice.site_budget (half_pos ht) e.1)
      (sq_nonneg _)

theorem bill_one (U V : Field M) (o : Site M) (t : ℝ) (e : Site M × Axis) :
    op.d (U e) (V e)^2 ≤ exp (t/2*dist (locate o) (locate e.1))*bill U V o t := by
  have z := single_le_sum (f:=fun e : Site M × Axis =>
    exp (-(t/2)*dist (locate o) (locate e.1)) * op.d (U e) (V e)^2)
    (fun _ _ => mul_nonneg (exp_pos _).le (sq_nonneg _)) (mem_univ e)
  rwa [neg_mul,exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _),mul_comm] at z

theorem local_patch (z : Local (rotate g U) o t b) (V : Field M) (s : Finset (Site M)) :
    Local (rotate g (patch U V s)) o t (2*b+2*bill U V o t) := by
  intro e
  have w : op.d (rotate g U e) (rotate g (patch U V s) e) ≤ op.d (U e) (V e) := by
    rw [frame_d]
    unfold patch
    split
    · exact le_rfl
    · rw [op.zero]; exact norm_nonneg _
  have a₀ : op.d (rotate g (patch U V s) e) 1 ≤ op.d (U e) (V e) + op.d (rotate g U e) 1 :=
    (op.triangle _ (rotate g U e) _).trans (add_le_add_left ((norm_sub_rev _ _).trans_le w) _)
  have h := pow_le_pow_left₀ (op_pos _) a₀ 2
  nlinarith only [h,z e,bill_one U V o t e,sq_nonneg (op.d (U e) (V e)-op.d (rotate g U e) 1)]

#print axioms sum_bill
#print axioms local_patch

end Orbit

end YMCS.Level.PureGuard
