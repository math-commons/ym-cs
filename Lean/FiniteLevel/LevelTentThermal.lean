import LevelTentGrowth
/-!
# Uniform radius controlling the winding term on every thermal grid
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
def Protected (γ : Grid D₀ θ k l.val) (t : ℝ) :=
  ∃ n : ℕ, 4*n ≤ γ.scheme.H ∧ k*exp (-(t*n)) ≤ 1

theorem protect (hθ : 0 < θ) (hD : 0 < D₀) (unit : 8*θ ≤ D₀*t) :
    ∀ᶠ k in atTop, ∀ γ : Grid D₀ θ k l.val, Protected γ t := by
  filter_upwards [high 4 hD hθ] with k hk
  intro γ
  let H := height D₀ θ k
  let n := H / 4
  have hn : 4*n ≤ H := by unfold n; omega
  have hh : H ≤ 8*n := by unfold n H; omega
  refine ⟨n,hn,?_⟩
  have h₀ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by have := γ.level; omega)
  have c₀ := Nat.le_ceil (Level.u D₀ k / (2*θ))
  have y₀ : D₀ * log k ≤ (H:ℝ)*θ := by
    unfold H height
    push_cast
    unfold Level.u at c₀ ⊢
    linarith only [(div_le_iff₀ (by positivity : 0 < 2*θ)).mp c₀]
  have z₀ : log k ≤ t*n := by
    apply le_of_mul_le_mul_left _ hD
    refine y₀.trans ((mul_le_mul_of_nonneg_right
      (show (H:ℝ) ≤ 8*n by exact_mod_cast hh) hθ.le).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right unit (Nat.cast_nonneg (α:=ℝ) n)]
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  exact (log_le_iff_le_exp h₀).mp z₀

#print axioms protect

end Tent

end YMCS.Level.PureGuard
