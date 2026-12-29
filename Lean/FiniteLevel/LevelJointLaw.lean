import LevelJointMoment
/-!
# An integrable majorant on the output cap and a real phase cost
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
def At (W : Comparison.Window l M) (I : Laws (fine l M)) (t R : ℝ) (V : Field M)
    (φ : Field (fine l M) → ℝ) (b : ℝ) :=
  LiftedAt W t I V φ ∧ AEMeasurable φ (prior (fine l M)) ∧
  (∀ z ∈ ball (0:ℂ) (2*R), Contour.tilt (prior (fine l M)) (weight W t I V) φ z ≠ 0) ∧
  Integrable (moment (weight W t I V) φ (2*R)) (prior (fine l M)) ∧
  (∫ U, moment (weight W t I V) φ (2*R) U ∂prior (fine l M)) < b

structure Test (W : Comparison.Window l M) (I : Laws (fine l M)) (s t R v : ℝ)
    (φ : Field M → Field (fine l M) → ℝ) (m : Field M → ℝ) : Prop where
  point : ∀ V ∈ Noise.region M s, At W I t R V (φ V) (m V)
  integrable : IntegrableOn m (Noise.region M s) (prior M)
  price : (∫ V in Noise.region M s, m V ∂prior M) ≤ exp v * admitted W s t I

lemma domination (W : Comparison.Window l M) (I : Laws (fine l M)) (V : Field M) (t : ℝ) :
    outgoing W t I V ≤ incoming W t I V := by
  unfold outgoing Cut.applyK incoming
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (ae_of_all _ fun U => by
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (W.cut.nn t U V)]
    rfl)

theorem At.spends {ψ : Field (fine l M) → ℝ} (p : At W₀ I₀ t R V ψ (m₀ V))
    (hr : 1 < R) :
    0 < incoming W₀ t I₀ V ∧ incoming W₀ t I₀ V < m₀ V ∧
    RealPrice (prior (fine l M)) (weight W₀ t I₀ V) ψ R (cost (incoming W₀ t I₀) m₀ V) := by
  have o : 0 < incoming W₀ t I₀ V :=
    (tilt_origin (kernel_nn _ _ _ _) (p.2.2.1 0 (mem_ball_self (by linarith)))).1
  have low : incoming W₀ t I₀ V < m₀ V := by
    refine lt_of_le_of_lt ?_ p.2.2.2.2
    have ig : Integrable (weight W₀ t I₀ V) (prior (fine l M)) := by
      by_contra bad
      unfold incoming at o
      rw [integral_undef bad] at o
      exact lt_irrefl _ o
    exact integral_mono ig p.2.2.2.1 (fun U => le_mul_of_one_le_right (kernel_nn _ _ _ _ U)
      (Real.one_le_exp (by have : 0 < R := zero_lt_one.trans hr; positivity)))
  have g₁ := reimburse o low
  exact ⟨o,low,g₁.1,p.2.2.2.1,p.2.2.2.2.le.trans_eq g₁.2.symm⟩

#print axioms domination
#print axioms At.spends

end Joint

end YMCS.Level.PureGuard
