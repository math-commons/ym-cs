import LevelCenterLog
/-!
# The central margin on every sufficiently large common even grid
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
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}
variable {u₀ : ℝ} {b₁ : ℕ}
variable {B : Schedule} {F : Logs} {L H : ℝ}
variable {p₀ : PhaseConstants} {ρ J : ℝ} {ht : 0 < t} {Q : Shape3 → Prop}
variable {Y : Shape3 → ℕ → Record}
variable {E : ℝ}

structure CenterBudget (g : Grid D θ K₀ l.val) (σ E : ℝ) (p₀ : PhaseConstants) : Prop where
  room : Margin (slackLog E K₀) (speed g σ)
  overhead : p₀.C * (216*(g.scheme.H:ℝ)^3) ≤ slackLog E K₀ / 2

theorem center_funded (l : ℕ+) (hD : 0 < D) (hθ : 0 < θ) (band : p₀.Band θ)
    (he : 0 < E) (hσ : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ g : Grid D θ k l.val, CenterBudget g σ E p₀ := by
  filter_upwards [log_budget hσ he,log_room hD hθ he p₀.C p₀.error] with k h w
  intro g
  exact ⟨⟨h.1,h.2.trans
    (mul_le_mul_of_nonneg_left (band.at_grid g 0).2.1 hσ.le)⟩,w⟩

theorem budget_levels (choices : InnerLevels P a h s δ p w r u₀ d m b₀ z q v)
    (p₀ : PhaseConstants) (hs : 0 < s) :
    ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
      ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ D, 0 < D → ∀ E, 0 < E →
        ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
          InnerRates g s r σ u₀ d m b₀ z q v ∧ p₀.Funded k g.scheme s σ d ∧
          CenterBudget g σ E p₀ ∧ Delayed P a h s δ p w r σ d g.scheme k ∧
          StopControl l k s r g.scheme ∧ Joined g s h σ d := by
  obtain ⟨σ₀,θ₀,hs₀,ht₀,f₀⟩ := funded_levels choices p₀ hs
  obtain ⟨e,he,band⟩ := p₀.band
  refine ⟨σ₀,min θ₀ e,hs₀,lt_min ht₀ he,?_⟩
  intro σ hσ x θ hθ y D hD E hE
  obtain ⟨m₀,m₁⟩ := le_min_iff.mp y
  have many := f₀ σ hσ x θ hθ m₀ D hD
  have paid := center_funded l hD hθ (band θ hθ m₁) hE hσ
  apply (many.and_eventually paid).mono
  rintro k ⟨⟨g,first,second,rest⟩,j₀⟩
  exact ⟨g,first,second,j₀ g,rest⟩

#print axioms center_funded
#print axioms budget_levels

end YMCS.Level.PureGuard
