import LevelJointLift
/-!
# An integrated phase estimate from the actual input collar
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
theorem Lift.step (z : Lift W₀ I₀ s t R y κ β) (guards : Guards W₀ a s r)
    (rare : (law M t).real (failure M r) ≤ 1/2)
    (e : Forest.LinkBall (cappedWeight (outer a) I₀) β C₁ (κ+2*c^2))
    (hr : 0 < r) (sub : r ≤ outer a) (hb : 1 ≤ β) (cap : 16 ≤ r*β)
    (wide : Forest.Wide (fine l M)) (a₁ : Forest.Prices c D₁) (inv : Slice.Admitted I₀.a)
    (ht₀ : 0 ≤ t) (hR : 2 ≤ R)
    (fee : 4 * exp y * ratioPrice M t * exp (treePrice (fine l M) β C₁ 0 D₁) ≤ exp v)
    (pay : scale R * (2*v) ≤ price) : Phase W₀ s t I₀ ht₀ price := by
  obtain ⟨i,b₀⟩ := cross e hr sub hb cap wide a₁ inv
  obtain ⟨φ,w₁⟩ := z.work guards i
  have k₁ : (raiseBy I₀ (outer a) κ β i).mass ≤ exp (treePrice (fine l M) β C₁ 0 D₁) *
      ∫ U in Noise.region (fine l M) r, ‖I₀.a U‖ ∂prior (fine l M) := by
    simpa only [Laws.mass,raised] using b₀
  exact (test w₁ ht₀ hR guards rare k₁ fee).phase hR ht₀ pay

#print axioms Lift.step

end Joint

end YMCS.Level.PureGuard
