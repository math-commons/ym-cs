import LevelMomentQuadratic
/-!
# Per-site lower comparison from the two compatible formulas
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

theorem PureChart.rep (x : PureChart P h D) :
    Represents P.core.rate P.L P.y h D := by
  obtain ⟨H,g₀,b₀⟩ := x
  refine ⟨H,0,g₀,?_⟩
  intro V g v e y₀
  rw [b₀ V g v e y₀,Complex.ofReal_re,zero_add]

theorem RealChart.rep (x : RealChart ht J ρ h β k I D) :
    Represents ht (J*k) ρ h (remainderAt β I D) := by
  obtain ⟨H,d,g₀,b₀⟩ := x
  exact ⟨H,d,g₀,fun V g v e y₀ => (b₀ V g v e y₀).2⟩

def ballPrice (P : Plan l 1) (ρ J : ℝ) := (4/ρ)^2 * J + (4/P.y)^2 * P.L

theorem RealChart.log_ball (x : RealChart ht J ρ h β k I D) (pure : PureChart P h D)
    (b : BallReady β h) (hy : 0 < ρ) (width : h ≤ ρ) (deep : h ≤ P.y)
    (hJ : 0 ≤ J) (level : (k:ℝ) ≤ β) (near : ∀ e, defect (V e) ≤ β⁻¹) :
    |Real.log ‖I.a V‖ - Real.log ‖I.a 1‖| ≤ ballPrice P ρ J * Forest.count M := by
  have q₀ := pure.rep.ball b P.core.width deep near
  have h₀ := x.rep.ball b hy width near
  have n₀ := (Forest.count_pos M).le
  have e₀ : |remainderAt β I D V - remainderAt β I D 1| ≤ (4/ρ)^2 * J * Forest.count M := by
    apply le_of_mul_le_mul_left _ b.1
    calc
      _ ≤ (4/ρ)^2 * (J*k) * Forest.count M := h₀
      _ ≤ (4/ρ)^2 * (J*β) * Forest.count M := by gcongr
      _ = _ := by ring
  have e₁ : |β*(D V - D 1)| ≤ (4/P.y)^2 * P.L * Forest.count M := by
    rwa [abs_mul,abs_of_pos b.1]
  unfold remainderAt at e₀
  unfold ballPrice
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp e₀).1,
    (abs_le.mp e₀).2,(abs_le.mp e₁).1,(abs_le.mp e₁).2])

#print axioms PureChart.rep
#print axioms RealChart.rep
#print axioms RealChart.log_ball

end YMCS.Level.PureGuard
