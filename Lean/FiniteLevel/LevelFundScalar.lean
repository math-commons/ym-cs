import LevelFundNoise
/-!
# Combining the mismatch cost and the fine-grid tree integral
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

namespace Joint
open Metric ZeroFree
variable {R B v θ price : ℝ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g m b₀ : X → ℝ}
variable {m₀ : Field M → ℝ} {φ : Field M → Field (fine l M) → ℝ}
variable {δ p w r₀ ρ₁ : ℝ} {d : ℕ} {U₁ : Field (fine l M)}
variable {I₁ : Laws (fine l M)} {ψ : Field (fine l M) → ℝ} {a₀ b₁ : ℝ}
variable {κ C₁ D₁ S : ℝ}
def Ratio (D₁ : ℝ) := ∀ l : ℕ+, ∀ M : Shape, ∀ t, 1 ≤ t →
    4 * ratioPrice M t ≤ exp (D₁ * Forest.count (fine l M))

def allowance (p₀ : PhaseConstants) (D₁ : ℝ) (M : Shape) :=
  (p₀.A-D₁)*Forest.count M

theorem fee (l : ℕ+) (M : Shape) (p₀ : PhaseConstants) (β : ℝ)
    (q₀ : Ratio D₁) (ht₀ : 1 ≤ t) :
    4 * exp (allowance p₀ D₁ (fine l M)) * ratioPrice M t *
      exp (treePrice (fine l M) β p₀.C 0 p₀.D) ≤ exp (p₀.exponent (fine l M) β) := by
  rw [mul_right_comm 4]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (q₀ l M _ ht₀)
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,Real.exp_le_exp]
  unfold allowance PhaseConstants.exponent Forest.treePrice Forest.slope
  linarith only [mul_nonneg p₀.lower (Forest.count_pos (fine l M)).le]

def radius (β η : ℝ) (k : ℕ) := β/(η*k)

theorem effective (hk : 0 < k) (hβ : 1 ≤ β) (hη : 0 < η) (enough : 8*η^2 ≤ p₀.K)
    (room : p₀.scale k β ≤ 1) : 2 ≤ radius β η k ∧ 2*scale (radius β η k) ≤ p₀.scale k β := by
  have y₀ : 0 < β := zero_lt_one.trans_le hβ
  have e : 2*scale (radius β η k) ≤ p₀.scale k β := by
    unfold scale radius PhaseConstants.scale
    rw [one_div,inv_div]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right enough (sq_nonneg _))
    ring
  refine ⟨?_,e⟩
  have p : 0 < radius β η k := by unfold radius; positivity
  have x := e.trans room
  unfold scale at x
  field_simp at x
  nlinarith

#print axioms fee
#print axioms effective

end Joint

end YMCS.Level.PureGuard
