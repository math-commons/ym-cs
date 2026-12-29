import LevelTentPrice
/-!
# Adaptive cutoff with an explicit finite-period remainder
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
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

namespace Tent
def target (a r : ℝ) (N : ℕ) (b : ℝ) :=
  fee a * b + exp (-(12*a*N)) * r^2

theorem choose_radius (ha : 0 < a) (r : ℝ) (N : ℕ) (hb : 0 ≤ b) :
    ∃ m, m ≤ N ∧ (0 < m → (6*(m:ℝ)+1)^2 * cap a m b ≤ |r|) ∧
      r^2 ≤ exp (12*a*(m+1)) * target a r N b := by
  let cond (j : ℕ) := r^2 ≤ exp (12*a*(j+1)) * target a r N b
  have last : cond N := by
    have p₀ := fee_pos ha
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg p₀.le hb)) (exp_pos _).le)
    rw [← mul_assoc,← exp_add]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_exp (by linarith))
  have ex : ∃ j, cond j := ⟨N,last⟩
  let m := Nat.find ex
  refine ⟨m,Nat.find_min' ex last,?_,Nat.find_spec ex⟩
  intro hp
  have prev : ¬ cond (m-1) := Nat.find_min ex (show m-1 < m by omega)
  unfold cond at prev
  rw [Nat.cast_sub hp,Nat.cast_one,sub_add_cancel] at prev
  have le₀ := (payment hb ha m).trans (show exp (12*a*m) * (fee a * b) ≤ r^2 from
    le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (exp_pos _).le (sq_nonneg _))) (exp_pos _).le) (le_of_not_ge prev))
  exact le_trans (le_abs_self _) (sq_le_sq.mp le₀)

#print axioms choose_radius

end Tent

end YMCS.Level.PureGuard
