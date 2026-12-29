import LevelPeakTests
import GaugeRate
/-!
# The upstream rectangular gauge rate supplies a uniform frame at peak scale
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

variable {w ξ : ℝ}

variable {L₀ : ℝ}

open YMCS.Peak.Lattice

theorem frame_estimate : ∃ b, 0 < b ∧ FrameEstimate b := by
  obtain ⟨K,hk,gauge⟩ := GaugeCover.gauge_rate
  refine ⟨2*K,by positivity,1,1,zero_lt_one,?_⟩
  intro M h hh _ wide U cap
  let n := ⌈1/h⌉₊
  have np : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have tall : Tall n M := fun i => Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr (wide i))
  have high : 1/(n:ℝ) ≤ h := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm]
    exact (div_le_iff₀ hh).mp (Nat.le_ceil _)
  obtain ⟨g,z⟩ := gauge M n np tall (h^2) (sq_nonneg _) U cap
  rw [Real.sqrt_sq hh.le] at z
  refine ⟨g,fun x i => (z (x,i)).le.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left high hk.le]

#print axioms frame_estimate

end YMCS.Level.PureGuard
