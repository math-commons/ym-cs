import LevelJointCharge
/-!
# Phase control with one positive integral for the entire step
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
theorem Test.phase (f₀ : Test W₀ I₀ s t R v φ m₀) (hr : 2 ≤ R) (ht : 0 ≤ t)
    (fee : scale R * (2*v) ≤ price) : Phase W₀ s t I₀ ht price := by
  have high : 1 < R := by linarith
  have each := fun V hV => ((f₀.point V hV).spends high).2.2.fiber
    (by linarith) (kernel_meas _ _ _ _) (kernel_nn _ _ _ _)
    (f₀.point V hV).2.1 (f₀.point V hV).2.2.1
  choose! F d q b using each
  let f : TiltData l M :=
    ⟨φ,cost (incoming W₀ t I₀) m₀,F,fun V => Real.log (incoming W₀ t I₀ V),
      fun _ => 0,scale R,2*v,R⟩
  have disk : f.Disk W₀ I₀ s t price := by
    refine ⟨show 0 ≤ scale R by unfold scale; positivity,scale_small hr,high,
      fun V hV => (f₀.point V hV).1,d,?_,?_,fee⟩
    · intro V hV z hz
      simpa only [f,Complex.ofReal_zero,mul_zero,add_zero,incoming] using q V hV z hz
    intro V hV
    refine ⟨2 * cost (incoming W₀ t I₀) m₀ V,le_of_eq ?_,b V hV⟩
    dsimp only [f,scale]
    ring
  exact disk.phase ht (f₀.charged hr ht)

#print axioms Test.phase

end Joint

end YMCS.Level.PureGuard
