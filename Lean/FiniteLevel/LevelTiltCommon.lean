import LevelTiltRecord
/-!
# Local phase and peak parameters are simultaneous on an unbounded sequence of levels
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
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}
variable {C D c κ a₀ : ℝ}
variable {p₀ : PhaseConstants} {k : ℕ}
variable {σ E : ℝ} {j m : ℕ} {g : Grid D θ k l.val} {S : Shape3}
variable {X : ℕ → Record} {P : Plan l 1} {i b₀ : ℕ} {J ρ u₀ z : ℝ}

theorem funded_levels (choices : InnerLevels P a h s δ p w r u₀ d m b₀ z q v)
    (p₀ : PhaseConstants) (hs : 0 < s) :
    ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
      ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ D, 0 < D →
        ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
          InnerRates g s r σ u₀ d m b₀ z q v ∧ p₀.Funded k g.scheme s σ d ∧
          Delayed P a h s δ p w r σ d g.scheme k ∧ StopControl l k s r g.scheme ∧
          Joined g s h σ d := by
  obtain ⟨σ₀,θ₀,hs₀,ht₀,f₀⟩ := choices
  obtain ⟨e,he,band⟩ := p₀.band
  refine ⟨σ₀,min θ₀ e,hs₀,lt_min ht₀ he,?_⟩
  intro σ hσ x θ hθ y D hD
  obtain ⟨m₀,m₁⟩ := le_min_iff.mp y
  have many := f₀ σ hσ x θ hθ m₀ D hD
  have paid := (band θ hθ m₁).funded hθ hD l hs hσ d
  apply (many.and_eventually paid).mono
  rintro k ⟨⟨g,first,rest⟩,j₀⟩
  exact ⟨g,first,j₀ g,rest⟩

#print axioms funded_levels

end YMCS.Level.PureGuard
