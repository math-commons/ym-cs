import LevelVertexLevel
/-!
# A fixed physical cutoff for the classical contribution and one level-dependent coefficient
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Vertex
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
theorem fixed_cut (s : Scale l m H) (τ : ℝ) (he : 0 < ε) :
    ∃ upper, 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
      5*δ ≤ highRadius s ∧ ∀ t, price s t δ 2 * supportPrice s (classPrice s τ) ≤
        ε/4*(δ/t)^2 := by
  let K := max 1 (supportPrice s (classPrice s τ))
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
  rw [price]
  calc
    _ ≤ (5*δ/highRadius s) * (5*(δ/t))^2 * K :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    _ = 125*δ*K/highRadius s * (δ/t)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b (sq_nonneg _)

def coeff (s : Scale l m H) (δ : ℝ) :=
  5*l.val*supportPrice s (lightPrice s 1)/(highRadius s*δ)

lemma coeff_nn (s : Scale l m H) (hd : 0 < δ) : 0 ≤ coeff s δ := by
  have := highRadius_pos s
  have := positive s (lightPrice s 1)
  unfold coeff
  positivity

#print axioms fixed_cut
#print axioms coeff_nn

end Vertex

end YMCS.Level.PureGuard
