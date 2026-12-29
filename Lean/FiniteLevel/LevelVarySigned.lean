import LevelVaryGrid
/-!
# End-to-end signed comparison from one-competitor tests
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
variable {L : Finset (Site M × Axis)}
variable {u v : Space M} {δ q : ℝ} {F : Field M → ℝ} {G : Dens M}
  {P : Plan l 1} {n m : ℕ}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
open YMCS.Contour
variable {J t ρ z s p w b : ℝ} {k : ℕ} {I : Laws M} {D : Field M → ℝ}
variable {S : Set (Field M)} {ht : 0 < t} {b' : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
variable {i d b₀ j : ℕ} {u₀ σ θ D₀ : ℝ} {X : ℕ → Record}
  {R : Shape3} {γ : Grid D₀ θ k l.val}

theorem Recorded.sparse_variation (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2)
    (fund : InnerRates γ s r σ u₀ d m b₀ z q (changeCost b₀ t J)) (sz : faces R ≤ 648)
    {Y : Laws (site γ.scheme R j)}
    (f : Recorded P a h s δ p w r d n (site γ.scheme R j) (betaAt γ.scheme j) k Y X)
    (rep : LocalRepairs P ht J ρ h u₀ r b₀ k q n X) (ph : Phases P a h s δ p w r σ d n X) :
    ‖asDensity (exactLaw l γ.scheme R k j n) - asDensity (capLaw s Y)‖ ≤
      (capLaw s Y).mass / exp (4*(σ*betaAt γ.scheme j)) :=
  f.inner_variation c fund sz (f.remove c bill rep hJ hy room) ph

theorem Recorded.sparse_checked (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (hJ : 0 ≤ J) (hy : 0 < ρ) (room : h ≤ ρ/2)
    (fund : InnerRates γ s r σ u₀ d m b₀ z q (changeCost b₀ t J)) (sz : faces R ≤ 648)
    {Y : Laws (site γ.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k Y X)
    (rep : LocalRepairs P ht J ρ h u₀ r b₀ k q n X) (ph : Phases P a h s δ p w r σ d n X)
    (price : PriceAt s σ (X n)) : Checked γ R s h σ d n X :=
  f.inner_checked c fund sz (f.remove c bill rep hJ hy room) ph price

#print axioms Recorded.sparse_variation
#print axioms Recorded.sparse_checked

end YMCS.Level.PureGuard
