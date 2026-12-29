import LevelTentMonomial
/-!
# Exponential decay at the anchor pays for the adaptive field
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
theorem spatial_series (hr : 0 < r) (T : OutputSeries M) (x : Site M)
    {z : Fin 4 → Config M} (hb : 0 ≤ b) (hz : ∀ p i, ‖z p i‖ ≤ 1)
    (e : ∀ i, ∑ p, z p i = 0)
    (sp : ∀ p i, ‖z p i‖^2 ≤ exp (r * dist (locate x) (fineMark M i)) * b) :
    ‖∑ p, (Hol.eval T (z p) - Hol.eval T 0)‖ ≤
      4*b*cost (w (fineMark M) hr.le {locate x}) T := by
  have s₀ : HasSum (fun m => ∑ p, (Hol.mon T m (z p) - Hol.mon T m 0))
      (∑ p, (Hol.eval T (z p) - Hol.eval T 0)) :=
    hasSum_sum fun p _ => ((Hol.series T (hz p)).hasSum.sub
      (Hol.series T (z:=0) (by simp)).hasSum)
  rw [← s₀.tsum_eq]
  exact tsum_of_norm_bounded ((SpatialCost.converges _ _).hasSum.mul_left _)
    (fun m => spatial_mon hr T x m hb hz e sp)

#print axioms spatial_series

end Tent

end YMCS.Level.PureGuard
