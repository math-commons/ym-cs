import LevelTentTrial
/-!
# Uniform local overlap budgets at arbitrarily large finite levels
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
theorem levels (choices : InnerLevels P a h s δ p w r u₀ d m b₀ z q v)
    (rates : Rates P h ρ J t η ξ p₀) (hs : 0 < s) (hh : 0 < h) :
    ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
      ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ D, 0 < D → 8*θ ≤ D*t → ∀ E, 0 < E →
        ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
          InnerRates g s r σ u₀ d m b₀ z q v ∧ p₀.Funded k g.scheme s σ d ∧
          CenterBudget g σ E p₀ ∧ Ready g h η p₀ ∧ Protected g t ∧ Delayed P a h s δ p w r σ d g.scheme k ∧
          StopControl l k s r g.scheme ∧ Joined g s h σ d := by
  obtain ⟨σ₀,θ₀,hs₀,ht₀,f₀⟩ := link_levels choices rates.base hs hh
  refine ⟨σ₀,θ₀,hs₀,ht₀,?_⟩
  intro σ hσ x θ hθ y D hD large E hE
  have many := f₀ σ hσ x θ hθ y D hD E hE
  apply (many.and_eventually (protect (l:=l) hθ hD large)).mono
  rintro k ⟨⟨g,first,second,third,fourth,rest⟩,j₀⟩
  exact ⟨g,first,second,third,fourth,j₀ g,rest⟩

#print axioms levels

end Tent

end YMCS.Level.PureGuard
