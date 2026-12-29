import LevelFundRecord
/-!
# The existing local correction pays for the entire larger input collar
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
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

variable {w ξ D₁ τ : ℝ}
namespace Joint
open Tent
theorem input_links (co : Corrections P ht J ρ h k n X)
    (c₀ : Buffered P a h s δ p w r u₀ d m) (nest : s ≤ outer u₀)
    (rates : Rates P h ρ J t η ξ p₀) (protect : Protected γ t)
    (ready : Ready γ h η p₀) (height : m ≤ γ.scheme.H)
    (cost : p₀.Funded k γ.scheme s σ d) (sz : faces R ≤ 648)
    {I₁ : Laws (site γ.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k I₁ X)
    (hi : 0 < i) (stop : i ≤ n) : Links p₀ (outer u₀) (X i) := by
  obtain ⟨C,A,G,old,part⟩ := co i hi stop
  obtain ⟨N,room,paid⟩ := protect
  have last : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have mesh := f.2.2.mesh (S:=γ.scheme) rfl last stop
  have tall : Tall m (X i).shape := by rw [mesh.1]; exact tall_site height _ _
  have wide : Tall (4*N) (X i).shape := by rw [mesh.1]; exact tall_site room _ _
  have cover : Noise.region (X i).shape (outer u₀) ⊆ tube (X i).shape h := by
    refine Set.Subset.trans ?_ ((c₀.room _ tall).trans (tube_mono
      (half_le_self c₀.choice.space.pos.le)))
    intro U f₀ x i j
    exact (f₀ x i j).trans (by unfold outer; nlinarith)
  have hy := rates.base.radius
  have sub₀ := rates.base.width.trans (half_le_self hy.le)
  have inv := f.admitted stop
  have growth := part.growth old inv c₀.choice.space rates.base.nn hy sub₀ rates.width
    wide paid rates.budget cover
  have hs := c₀.choice.inner.trans c₀.choice.nested
  have cap : 16 ≤ outer u₀*(X i).coupling := by
    rw [mesh.2]
    exact (cost R sz _).cap.trans (mul_le_mul_of_nonneg_right nest (positive _ _).le)
  have level := ready (n-i+0)
  rw [← mesh.2] at level
  refine growth.link old inv c₀.choice.space part.real rates.base.lower cover
    (hs.trans_le nest) cap hy sub₀ rates.base.deep rates.base.nn
    level.1 level.2.1 rates.base.price ?_
  rw [add_mul η]
  exact add_le_add_left level.2.2 _

#print axioms input_links

end Joint

end YMCS.Level.PureGuard
