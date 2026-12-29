import LevelTentAngle
/-!
# Weighted row bound at a single site under four color changes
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
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

namespace Tent
def sample (T : OutputSeries M) (ρ : ℝ) (v : Space M) :=
  (Hol.eval T (fun i => divide ρ v i)).re

def Invariant (T : OutputSeries M) (ρ : ℝ) :=
  ∀ {v u : Space M} {g : Frames M}, ‖v‖ ≤ ρ → ‖u‖ ≤ ρ → lift v = rotate g (lift u) →
    sample T ρ v = sample T ρ u

lemma Radius.spin (z₀ : Radius ρ h r) (small : Small (3*r) V) (p : Fin 4) :
    ‖turnPoint V p‖ ≤ ρ ∧ lift (turnPoint V p) = rotate (halfSpin p) V :=
  z₀.inChart (fun e => (spun V p e).trans_lt (small e))

theorem Radius.weight (z₀ : Radius ρ h r) (small : Small (3*r) V) (hy : 0 < ρ)
    (cost : ∀ e : Site M × Axis, (op.d (V e) 1)^2 ≤
      exp (t * dist (locate x) (locate e.1)) * b) (p : Fin 4) (i : AngleSlot M) :
    |divide ρ (turnPoint V p) i|^2 ≤
      exp (t * dist (locate x) (fineMark M i)) * ((2/ρ)^2*b) := by
  change |ρ⁻¹ * unpack (turnPoint V p) i|^2 ≤ _
  rw [abs_mul,abs_inv,abs_of_pos hy,mul_pow]
  have a₀ := pow_le_pow_left₀ (abs_nonneg _) (z₀.angles small p i) 2
  rw [mul_pow] at a₀
  refine (mul_le_mul_of_nonneg_left (a₀.trans
    (mul_le_mul_of_nonneg_left (cost i.1) (sq_nonneg _))) (sq_nonneg _)).trans_eq ?_
  unfold fineMark
  ring

#print axioms Radius.spin
#print axioms Radius.weight

end Tent

end YMCS.Level.PureGuard
