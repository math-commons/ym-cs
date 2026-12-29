import LevelSpreadSelect
/-!
# A fixed clipped reference on the same small chart
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Spread
open YMCS.Ward.Path YMCS.LatticePaths
open ScoreRows.Propagation.VacuumDensity
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.TreeQuotient (segment rev)
variable {l : ℕ+} {M : Shape} {U : Field M} {Y : Field (fine l M)}
  {x o : Site M} {i j : Axis} {p q : List Dir} {ε a b c : ℝ} {m n : ℕ}
open Schur.Estimate
variable {V : Field M} {y : Site (fine l M)}
open YMCS.Level.Noise YMCS.Ward.Path
variable {P : Plan l 1} {β δ s h t w r u₀ σ α K ρ : ℝ} {A : Field (fine l M) → ℝ}
  {W : Comparison.Window l M} {E : Branch l M β 1 A}
  {g : Frames M} {Z : Field (fine l M)} {d : ℕ}
def clip (ρ : ℝ) (U : Field M) : Field M :=
  fun e => if op.d (U e) 1 < 2*ρ then U e else 1

lemma clip_small (hr : 0 < ρ) (V : Field M) : Small (2*ρ) (clip ρ V) := by
  intro e
  unfold clip
  split
  · assumption
  · rw [op.zero]; positivity

theorem clip_square (hU : Small ρ U) (V : Field M) :
    square U (clip ρ V) ≤ square U V := by
  refine sum_le_sum fun e _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  unfold clip
  split
  · exact le_rfl
  next h =>
    have a₀ : op.d (V e) 1 ≤ op.d (U e) (V e) + op.d (U e) 1 := by
      simpa only [deq,dist_comm (V e) (U e)] using op.triangle (V e) (U e) 1
    change op.d (U e) 1 ≤ op.d (U e) (V e)
    linarith only [a₀,not_lt.mp h,hU e]

def aligned (f : Frames (fine l M)) (Y : Field (fine l M)) :=
  rotate f (Vacuum.project l M Y)

def ref (ρ : ℝ) (f : Frames (fine l M)) (V : Field M) :=
  clip ρ (rotate f (spread l V))

theorem aligned_cont (f : Frames (fine l M)) : Continuous (fun Y => aligned f Y) := by
  refine continuous_pi fun e => ?_
  exact (continuous_const.mul ((continuous_apply e).comp (cont_project _ _))).mul continuous_const

lemma aligned_energy (f : Frames (fine l M)) (Y : Field (fine l M)) :
    energy (aligned f Y) = energy Y := by
  rw [aligned,energy_rotated,Vacuum.project,energy_rotated]

theorem reference (f : Frames (fine l M)) (Y : Field (fine l M)) (V : Field M)
    (sm : Small ρ (aligned f Y)) :
    square (aligned f Y) (ref ρ f V) ≤
      price l * (energy Y + Joint.noise (V*(Vacuum.predict l M Y)⁻¹)) := by
  refine (clip_square sm _).trans ?_
  unfold square aligned
  simp only [frame_d]
  exact total Y V

#print axioms aligned_cont
#print axioms aligned_energy
#print axioms reference

end Spread

end YMCS.Level.PureGuard
