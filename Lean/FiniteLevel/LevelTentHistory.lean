import LevelTentThermal
/-!
# Overlap-only real test on each positive-depth output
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

namespace Tent
def Anchors (P : Plan l 1) (ht : 0 < t) (J ρ h u₀ r : ℝ) (m k : ℕ) (q : ℝ)
    (n : ℕ) (X : ℕ → Record) :=
  ∀ i, 0 < i → i ≤ n →
    ∃ (C : Schur.Cov (X i).shape) (A : Field (X i).shape → ℝ) (G : Dens (X i).shape),
      P.Has i (X i).shape (X i).coupling C A G ∧
      LocalCorrection ht J ρ h (X i).coupling k (X i).law (candidate i P.t (X i).coupling A G) ∧
      (i < n → OneMove (collar (X i).shape u₀ \ Noise.region (X i).shape r) m h q
        (actionAt P i (X i).coupling A G))


structure Rates (P : Plan l 1) (h ρ J t η ξ : ℝ) (p₀ : PhaseConstants) : Prop where
  base : ComparisonRates P h ρ J η p₀
  width : Radius ρ h ξ
  budget : localPrice ρ J t ≤ p₀.C

theorem Anchors.outputs (out : Anchors P ht J ρ h u₀ r b₀ k q n X)
    (c : Buffered P a h s δ p w r u₀ d m) (rates : Rates P h ρ J t η ξ p₀)
    (protect : Protected γ t) (height : m ≤ γ.scheme.H)
    {I₁ : Laws (site γ.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k I₁ X) :
    Outputs P ht J ρ h u₀ s r b₀ k q p₀.C n X := by
  intro i hi stop
  obtain ⟨C,A,G,old,part,move⟩ := out i hi stop
  obtain ⟨N,room,paid⟩ := protect
  have last : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have mesh := f.2.2.mesh (S:=γ.scheme) rfl last stop
  have tall : Tall m (X i).shape := by rw [mesh.1]; exact tall_site height _ _
  have wide : Tall (4*N) (X i).shape := by rw [mesh.1]; exact tall_site room _ _
  have cover := (c.choice.cover _ tall).trans (tube_mono (half_le_self c.choice.space.pos.le))
  have hy := rates.base.radius
  exact ⟨C,A,G,old,part.real,part.growth old (f.admitted stop) c.choice.space
    rates.base.nn hy (rates.base.width.trans (half_le_self hy.le)) rates.width wide
    paid rates.budget cover,move⟩

#print axioms Anchors.outputs

end Tent

end YMCS.Level.PureGuard
