import FrameProxy
import TileCoercive
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Smoothing.MatrixData
open scoped Matrix.Norms.L2Operator
variable {R₀ c : ℝ} {u₁ v₁ a : ℝ} {D₀ R J : ℝ} {h : 0 < r} {ha : 0 < a}
  {G : Dens (fine l M)} {F : Dens M}
variable {N : Shape} {C₀ : Schur.Cov N} {A₀ : Field N → ℝ} {F₀ : Dens N}
  {n : ℕ} {s L W : ℝ}

theorem fixed_prediction (g : Frames (fine l M)) (U : Field (fine l M))
    (p : ∀ x, g (Cells.start l x) = 1) :
    Vacuum.predict l M (rotate g U) = Vacuum.predict l M U := by
  rw [Slice.covariance]
  funext e
  simp [rotate,cornersOf,p]

theorem smooth_identity (core : AtCore B P Q E q m H r D) (b : 0 < β) (ht : 0 < τ)
    (same : Matches P q)
    {V : Field M} (x : Small q V) (y : Small q (E.center V))
    {U : Field (fine l M)} (z : Small q U)
    {g : Frames (fine l M)} (p : ∀ x, g (Cells.start l x) = 1)
    (j : U = rotate g (E.center V)) :
    Q V / (β/l.val) = l.val * (P U/β) +
      Squares.links (Squares.mismatch V U)/τ := by
  have k : P U = P (E.center V) := by
    rw [j] at z ⊢
    exact same _ _ y z
  have i : Squares.links (Squares.mismatch V U) = Vacuum.distance l M (E.center V) V := by
    unfold Squares.links Squares.mismatch Vacuum.distance
    rw [j,fixed_prediction _ _ p,sum_comm]
    rfl
  rw [i,k,core.output _ x]
  change (P _ + β/l.val/τ * Vacuum.distance l M (E.center V) V) / _ = _
  field_simp

lemma tiny_faces {U : Field M} (h : Small (1/4) U) : Forest.flat 1 U := by
  intro x i j
  have g := Forest.face_change (U := (1:Field M)) (V := U) (s := 1/4)
    (fun e => (h e).le) x i j
  have o : face (1:Field M) x i j = 1 := by simp [face]
  rw [o,deq (1:SU),dist_self] at g
  have y : op.d (face U x i j) 1 ^ 2 = 2 * defect (face U x i j) := wilson_norm _
  have k : 0 ≤ op.d (face U x i j) 1 := norm_nonneg _
  nlinarith

end
end YMCS.Torus.Vacuum.Slice.Continuation
