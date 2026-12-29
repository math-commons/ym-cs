import LevelTentLevels
/-!
# Order of choices for the local gauge and sparse competitor tests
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
theorem tests :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ P : Plan l 1, ∀ a ρ : ℝ, 0 < a → 0 < ρ →
        ∃ h₀ η κ ξ, 0 < h₀ ∧ 0 < η ∧ 0 < κ ∧ ∀ h, 0 < h → h ≤ h₀ →
          (∀ t J K A : ℝ, 0 ≤ J → 0 < K → 0 ≤ A →
            ∃ p₀ : PhaseConstants, Rates P h ρ J t η ξ p₀ ∧ p₀.κ = κ ∧ p₀.K = K ∧ p₀.A = A) ∧ ∃ limit, 0 < limit ∧ ∀ u₀, 0 < u₀ → u₀ ≤ limit →
            ∃ e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
              ∃ (d : ℕ) (upper : ℝ), 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
                ∃ p w r m, Buffered P a h s δ p w r u₀ d m ∧
                  ∀ (b₀ : ℕ) (q t J : ℝ), 0 < q → 0 < t → 0 ≤ J →
                    ∃ z, Bill P h b₀ z q ∧
                      InnerLevels P a h s δ p w r u₀ d m b₀ z q (changeCost b₀ t J) := by
  obtain ⟨L₁,f⟩ := sparse_levels
  obtain ⟨L₂,g⟩ := gentle (τ:=1) zero_lt_one
  refine ⟨max L₁ L₂,?_⟩
  intro l odd big high
  obtain ⟨e₁,e₂⟩ := max_lt_iff.mp high
  obtain ⟨P,j⟩ := f l odd big e₁
  refine ⟨P,?_⟩
  intro a ρ ha hy
  obtain ⟨h₁,ph₁,x⟩ := j a ρ ha hy
  obtain ⟨h₂,η,κ,ph₂,he,hk,y⟩ :=
    P.rates (by omega) (g l odd (by omega) e₂) hy
  obtain ⟨h₃,ξ,ph₃,y₀⟩ := radius hy
  refine ⟨_,η,κ,ξ,lt_min ph₁ (lt_min ph₂ ph₃),he,hk,?_⟩
  intro h ph bound₀
  obtain ⟨v₁,v₀⟩ := le_min_iff.mp bound₀
  obtain ⟨v₂,v₃⟩ := le_min_iff.mp v₀
  refine ⟨?_,(x h ph v₁).2⟩
  intro t J K A nn pk na
  obtain ⟨p₀,rates,c₁,c₂,c₃,paid⟩ := y h v₂ J K A (localPrice ρ J t) nn pk na
  exact ⟨p₀,⟨rates,y₀ h v₃,paid⟩,c₁,c₂,c₃⟩

#print axioms tests

end Tent

end YMCS.Level.PureGuard
