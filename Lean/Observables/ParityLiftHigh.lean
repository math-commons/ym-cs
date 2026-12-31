import ParityLiftNorm
import CommonDisk
import RealDomain
import ParitySchurRead
/-!
# Uniform control of the high angular input, with the small factor restored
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
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open Retained
open ScoreRows.Propagation

def BoundedHigh (l : ℕ+) (τ D : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (Cells.fine l M)} {A : Field (Cells.fine l M) → ℝ},
    Solved τ (Cells.fine l M) β C A → Branch l M β τ A →
    ∀ (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1))
      (Y : Modes l M) (i : Free l M),
      ‖(YMCS.HighForm.root W.symm (WithLp.toLp 2 Y : Space2 l M)) i‖ ≤ D * ‖Y‖

theorem high_constant (l : ℕ+) (ht : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ BoundedHigh l τ D := by
  obtain ⟨γ,D,p,g⟩ := Conversion.simultaneous_roots l ht
  refine ⟨max D 1,lt_max_of_lt_right zero_lt_one,?_⟩
  intro M β C A old B W Y i
  obtain ⟨H,m,_⟩ := (g γ p le_rfl).1 old B
  rw [form_unique W H]
  refine le_trans (m i _ ‖Y‖ ?_) (mul_le_mul_of_nonneg_right (le_max_left D 1) (norm_nonneg _))
  intro j
  exact (norm_le_pi_norm Y j).trans (le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg p.le dist_nonneg)))

lemma direction_filled {M : Shape} (Y : Space2 l M) {D : ℝ} (h : 0 ≤ D)
    (k : ∀ i, ‖Y i‖ ≤ D) (t : ℝ) :
    ‖Retained.direction t (filled Y)‖ ≤ |(t/2)⁻¹| * D := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  rw [Retained.direction,norm_mul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  change ‖fill Y i.1 i.2‖ ≤ D
  rw [fill]
  split
  · simpa using h
  next a => exact (PiLp.norm_apply_le (Y ⟨i.1,a⟩) i.2).trans (k _)

def highConstant (p : Setup l τ 1) (D : ℝ) := |(p.t/2)⁻¹| * D

theorem high_norm {D : ℝ} (a : 0 < D) (h : BoundedHigh l τ D)
    (v : Passage r X z ρ) (T : v.Core) (Y : Modes l v.w.M) :
    ‖Retained.direction p.t (v.high T Y)‖ ≤ highConstant p D * (v.w.ε * ‖Y‖) := by
  obtain ⟨C,old⟩ := v.w.edge.solved
  have := v.w.he
  refine (direction_filled (Slice.offset T v.w.ε Y)
    (show 0 ≤ v.w.ε * (D * ‖Y‖) by positivity) ?_ p.t).trans_eq ?_
  swap
  · unfold highConstant
    ring
  intro i
  rw [Slice.offset,root_eq (v.form T) T (v.same_op T).symm]
  rw [PiLp.smul_apply]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos v.w.he]
  exact mul_le_mul_of_nonneg_left (h old v.w.D (v.form T) Y i) v.w.he.le

#print axioms high_constant
#print axioms direction_filled
#print axioms high_norm
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
