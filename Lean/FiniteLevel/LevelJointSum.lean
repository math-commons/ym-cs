import LevelJointAcceptance
/-!
# Only one input mass comparison and one scalar inequality are needed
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
theorem test (work : ∀ V ∈ Noise.region M s, Work W₀ I₀ I₁ t R y V (φ V))
    (ht₀ : 0 ≤ t) (hr : 2 ≤ R) (guards : Guards W₀ a s r)
    (rare : (law M t).real (failure M r) ≤ 1/2)
    (bound : I₁.mass ≤ exp b₁ * ∫ U in Noise.region (fine l M) r, ‖I₀.a U‖ ∂prior (fine l M))
    (fee : 4 * exp y * ratioPrice M t * exp b₁ ≤ exp v) :
    Test W₀ I₀ s t R v φ (bill W₀ I₁ y t) := by
  have h₂ := div_nonneg ht₀ (by norm_num : (0:ℝ) ≤ 2)
  have f : Integrable (incoming W₀ (t/2) I₁) (prior M) := W₀.cut.int_apply h₂ I₁.ia.norm
  refine ⟨fun V hV => (work V hV).billed ht₀ hr,
    ((f.const_mul (exp y * ratioPrice M t)).const_mul 2).integrableOn,?_⟩
  unfold bill
  rw [integral_const_mul,integral_const_mul,← positive_cap W₀ s h₂]
  have admitted₀ := half_admitted guards rare I₀
  have low : 0 ≤ admitted W₀ s t I₀ := integral_nonneg fun _ => norm_nonneg _
  have q := ratio_pos M t
  have u₁ : admitted W₀ s (t/2) I₁ ≤ exp b₁ * (2 * admitted W₀ s t I₀) := by
    refine (upper _ _ _ _).trans (bound.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith only [admitted₀]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u₁
    (by positivity : 0 ≤ exp y * ratioPrice M t)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right fee low)

#print axioms test

end Joint

end YMCS.Level.PureGuard
