import LevelDressedValue
import LevelDressedGain
/-!
# The two analytic estimates from incoming rows
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace YMCS.Level.PureGuard
namespace Dressed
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
open Vertex
theorem pair (ht : 0 < t) (hd : 0 < δ) (cut : 5*δ ≤ highRadius s)
    (a : Heavy s Z C L)
    (b : Light s Z (3*(J*n)) β I D) (w : Bound s Z)
    (he : 0 < ε) (hz : 0 ≤ K*n/β) (h₁ : K*n/β ≤ ε/4)
    (classical₀ : price s t δ 2 * supportPrice s (bulk s C) ≤ ε/4*(δ/t)^2)
    (other : price s t δ 0 * supportPrice s (fee s (3*(J*n))) ≤ K*n/β*(δ/t)^2) :
    Source.Pair ε K β n (δ/t) (Dressed.logAt s t δ Z L D) := by
  have p := (parts ht hd cut (heavy L) (bulk_row a) (by positivity : 0 ≤ ε/4)
    classical₀).1
  have v := parts ht hd cut airy_part (fee_row b w) hz other
  have z := Source.Represents.mix 1 (div_pos hd ht) p v.1
    (by rw [norm_one]; linarith : ε/4 + ‖(1:ℂ)‖*(K*n/β) ≤ ε/2)
  constructor
  · simpa only [Dressed.logAt,Complex.add_re,Complex.ofReal_re,Complex.ofReal_add,one_mul] using z
  · simpa only [Dressed.logAt,Complex.add_im,Complex.ofReal_im,zero_add] using v.2

#print axioms pair

end Dressed

end YMCS.Level.PureGuard
