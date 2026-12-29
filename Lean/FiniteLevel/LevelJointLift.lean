import LevelJointSupport
/-!
# An energy bound on a phase difference on actual accepted pairs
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
def Lift (W : Comparison.Window l M) (I : Laws (fine l M)) (s t R y κ β : ℝ) :=
  ∀ V ∈ Noise.region M s, ∃ ψ : Field (fine l M) → ℝ,
    LiftedAt W t I V ψ ∧ AEMeasurable ψ (prior (fine l M)) ∧
    (∀ z ∈ ball (0:ℂ) (2*R), Contour.tilt (prior (fine l M)) (weight W t I V) ψ z ≠ 0) ∧
    ∀ U, W.cut.K t U V ≠ 0 →
      2*R*|ψ U| ≤ y + energyWeight κ β U + t/2 * noise (V*(Vacuum.predict l M U)⁻¹)

theorem Lift.work (z : Lift W₀ I₀ s t R y κ β) (guards : Guards W₀ a s r)
    (i : Integrable (Forest.tilted (cappedWeight (outer a) I₀) κ β) (prior (fine l M))) :
    ∃ φ : Field M → Field (fine l M) → ℝ, ∀ V ∈ Noise.region M s,
      Work W₀ I₀ (raiseBy I₀ (outer a) κ β i) t R y V (φ V) := by
  choose! φ p using z
  refine ⟨φ,fun V hV => ⟨(p V hV).1,(p V hV).2.1,(p V hV).2.2.1,?_⟩⟩
  intro U active
  have x := (p V hV).2.2.2 U active
  rw [raised,Forest.tilted,cappedWeight,Set.indicator_of_mem (support guards hV active)]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr x) (norm_nonneg _)).trans_eq ?_
  rw [exp_add,exp_add]
  ring

#print axioms Lift.work

end Joint

end YMCS.Level.PureGuard
