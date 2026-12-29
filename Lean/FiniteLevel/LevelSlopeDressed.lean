import LevelDressedPair
import LevelSlopeVertices
/-!
# The later exponent with the linear charge isolated
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace YMCS.Level.PureGuard
namespace Slope
open Dressed
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
open ScoreRows ScoreRows.Propagation Assembly YMCS.SeriesGradient YMCS.ClassicalTail
variable {η y h : ℝ} {R : Dens (fine l M)} {hr : 0 ≤ r}
variable {A : Field (fine l M) → ℝ} {Z : Form (Slice.bare l M 1 A V U)}
  {Y : Field (fine l M) → ℂ} {d : ℝ}
open Weighted
variable {C₁ K : ℝ} {i : ℕ}
open Schur.Window Schur.Window.Density
variable {I : Comparison.Laws (fine l M)} {ht : 0 < t} {A₀ : Field (fine l M) → ℝ}
theorem later_linear {Z : Form (Slice.bare l M 1 (normalizedAction β A) V U)}
    {r₀ : ℝ} {h₀ : 0 ≤ r₀} {T : Axis → AbsoluteComposition.Series Axis}
    (ph : 0 < h) (a : h ≤ y) (u : h ≤ ρ) (map : Change h s.ρ T)
    (b : s.r ≤ r) (j : s.r ≤ r₀) (f : Paid hr C y β A)
    (law : Density h₀ (3*(J*n)) ρ h β I (normalizedAction β A))
    (v : Bound s Z) (w : Small s.η U) (g : ChartSize s.ρ η) (e : Small η V)
    (hd : 0 < δ) (he : 0 < ε) (cut : 5*δ ≤ highRadius s)
    (bill : Vertex.price s t δ 2 * supportPrice s (bulk s C) ≤ ε/4*(δ/t)^2)
    (hn : 1 ≤ n) (hb : 0 < β) (pt : 0 < t) (units : OutputUnits β l t)
    (tiny : constantAt s J δ*n/β ≤ ε/4) :
    ∃ P, Quantity.Linear ε (δ/t) (2*(constantAt s J δ*n/β)*(δ/t)) P ∧
      ∀ X ∈ Comparison.Window.balls l M (δ/t), varying Z I.a t X = Complex.exp (P X) := by
  obtain ⟨d⟩ := raw v w
  obtain ⟨p⟩ := patch d map ph
  obtain ⟨L,x⟩ := heavy_at p ph a b f v w g e
  obtain ⟨D,z⟩ := light_at p ph le_rfl u j law
  have k := constantAt_nn s J hd
  exact ⟨_,vertices pt hd cut (bulk_row x) airy_part (fee_row z v) he (by positivity) tiny bill (small_gain s hd hn pt hb units),
    value_at pt hd cut x z v units⟩

#print axioms later_linear

end Slope

end YMCS.Level.PureGuard
