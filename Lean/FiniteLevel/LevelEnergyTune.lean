import LevelEnergyLevels
/-!
# Tightening the free constants for the first retained step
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
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

variable {w ξ D₁ τ : ℝ}
namespace Joint
open Tent
variable {L₀ : ℝ}
variable {src : Setup γ P a h s δ p w r u₀ d m L₀ z t J ρ η ξ σ p₀ D₁ τ E}
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible


theorem tune (v₀ : Rates P h ρ J t η ξ p₀) :
    ∃ p₁ : PhaseConstants, Rates P h ρ J t η ξ p₁ ∧ p₁.κ = min p₀.κ (1/4) ∧
      p₁.K = p₀.K ∧ p₁.A = p₀.A ∧ 49 ≤ p₁.C ∧ p₁.κ+2*p₁.c^2 ≤ 1/2 := by
  let c₁ := min p₀.c (1/4)
  have hp : 0 < c₁ := lt_min p₀.decay (by norm_num)
  obtain ⟨D₀,price⟩ := Forest.prices hp
  let p₁ : PhaseConstants :=
    ⟨p₀.K,p₀.coeff,p₀.A,p₀.offset,min p₀.κ (1/4),lt_min p₀.coupling (by norm_num),
      max 49 p₀.C,p₀.error.trans (le_max_right _ _),c₁,hp,p₀.d₀,p₀.lower,D₀,price⟩
  have low : p₁.κ + 2*p₁.c^2 ≤ p₀.κ + 2*p₀.c^2 :=
    add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le (min_le_left _ _) 2) (by norm_num))
  have coef : p₁.κ+2*p₁.c^2 ≤ 1/2 := by
    have k₁ : p₁.κ ≤ 1/4 := min_le_right _ _
    have c₂ : p₁.c ≤ 1/4 := min_le_right _ _
    linarith only [k₁,pow_le_pow_left₀ p₁.decay.le c₂ 2]
  obtain ⟨g,top,budget⟩ := v₀
  have j : p₀.C ≤ p₁.C := le_max_right _ _
  refine ⟨p₁,⟨⟨g.reserve,?_,g.price.trans j,g.deep,g.radius,g.width,g.nn⟩,
    top,budget.trans j⟩,rfl,rfl,rfl,le_max_left _ _,coef⟩
  intro M β C A G n old
  obtain ⟨zero,f⟩ := g.lower old
  exact ⟨zero,fun U z₀ => (mul_le_mul_of_nonneg_right (add_le_add le_rfl low)
    (energy_nonneg U)).trans (f U z₀)⟩

#print axioms tune

end Joint

end YMCS.Level.PureGuard
