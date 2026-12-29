import LevelVertexScale
import LevelSlopeVertices
/-!
# The microscopic exponent with the linear charge isolated
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Slope
open Vertex
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {W : Form (Slice.bare l M τ energy V U)} {k : ℤ}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
theorem bare_linear (ht : 0 < t) (hd : 0 < δ) (he : 0 < ε)
    (cut : 5*δ ≤ highRadius s) (w : Controls m H W)
    (u : Small s.η U) {b : ℝ} (chart : ChartSize s.ρ b) (v : Small b V)
    (classical₀ : price s t δ 2 * supportPrice s (classPrice s τ) ≤ ε/4*(δ/t)^2)
    (hn : 1 ≤ n) (hb : 0 < β) (units : OutputUnits β l t)
    (tiny : Vertex.coeff s δ * n / β ≤ ε/4) :
    ∃ P, Quantity.Linear ε (δ/t) (2*(Vertex.coeff s δ*n/β)*(δ/t)) P ∧
      ∀ X ∈ Comparison.Window.balls l M (δ/t), varying W (density β n) t X = Complex.exp (P X) := by
  have a := first_range W
  have p := (allowed_pos s).le
  have f : allowed s ≤ s.limit := min_le_left _ _
  obtain ⟨L,d⟩ := classical_expansion W s w a u chart v p f τ
  obtain ⟨D,j⟩ := high_ratio W s w a u (n:ℤ) p f
  have g := gain s hd hn ht hb units
  have k := coeff_nn s hd
  exact ⟨_,vertices ht hd cut (class_row d) (airy s W D) (light_row j w) he (by positivity) tiny classical₀ g,
    identified ht hd cut d j w units⟩

#print axioms bare_linear

end Slope

end YMCS.Level.PureGuard
