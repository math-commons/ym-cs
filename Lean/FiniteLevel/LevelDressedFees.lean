import LevelDressedRows
/-!
# Uniform choice of the high cutoff and the tilt price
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
theorem fixed (s : Scale l m H) (C : ℝ) (he : 0 < ε) :
    ∃ upper, 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
      5*δ ≤ highRadius s ∧ ∀ t, price s t δ 2 * supportPrice s (bulk s C) ≤
        ε/4*(δ/t)^2 := by
  let K := max 1 (supportPrice s (bulk s C))
  have a : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have p := highRadius_pos s
  refine ⟨min (highRadius s/5) (ε*highRadius s/(500*K)),by positivity,?_⟩
  intro δ hd h
  obtain ⟨y,z⟩ := le_min_iff.mp h
  refine ⟨by linarith,?_⟩
  intro t
  have b : 125*δ*K/highRadius s ≤ ε/4 := by
    rw [div_le_iff₀ p]
    linarith [(le_div_iff₀ (by positivity)).mp z]
  rw [Vertex.price]
  calc
    _ ≤ (5*δ/highRadius s) * (5*(δ/t))^2 * K :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    _ = 125*δ*K/highRadius s * (δ/t)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b (sq_nonneg _)

def constantAt (s : Scale l m H) (J δ : ℝ) :=
  5*l.val*supportPrice s (fee s (3*J))/(highRadius s*δ)

lemma constantAt_nn (s : Scale l m H) (J : ℝ) (hd : 0 < δ) : 0 ≤ constantAt s J δ := by
  have := highRadius_pos s
  have := Vertex.positive s (fee s (3*J))
  unfold constantAt
  positivity

#print axioms fixed
#print axioms constantAt_nn

end Dressed

end YMCS.Level.PureGuard
