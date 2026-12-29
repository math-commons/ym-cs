import LevelJointSum
/-!
# The small-cap floor pays for the tilted integral on the larger input cap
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
lemma narrower (e : Forest.LinkBall (cappedWeight S I) β C₁ q)
    (hr : 0 < r) (sub : r ≤ S) (hb : 0 < β) (cap : 16 ≤ r*β) :
    Forest.LinkBall (cappedWeight r I) β C₁ q := by
  have eq (U : Field M) (cover : U ∈ Noise.region M r) :
      cappedWeight r I U = cappedWeight S I U := by
    have y₁ : U ∈ Noise.region M S := fun x i j => (cover x i j).trans sub
    rw [cappedWeight,cappedWeight,Set.indicator_of_mem cover,Set.indicator_of_mem y₁]
  have one := eq 1 (vacuum_in M hr.le)
  constructor
  · intro U near
    have z : U ∈ Noise.region M r := fun x i j =>
      le_of_mul_le_mul_left ((Forest.WilsonBall.face_price hb near x i j).trans
        (cap.trans_eq (mul_comm _ _))) hb
    rw [one,eq U z]
    exact e.inside _ near
  intro U hU
  have cover : U ∈ Noise.region M r :=
    by_contra fun z => hU (Set.indicator_of_notMem z _)
  rw [eq U cover] at hU
  rw [one,eq U cover]
  exact e.upper U hU

lemma cap_frames (inv : Slice.Admitted I.a) (r : ℝ) (k : Frames M) (V : Field M) :
    cappedWeight r I (rotate k V) = cappedWeight r I V := by
  simp [cappedWeight,Set.indicator,inv.inv,flat_orbit]

#print axioms narrower
#print axioms cap_frames

end Joint

end YMCS.Level.PureGuard
