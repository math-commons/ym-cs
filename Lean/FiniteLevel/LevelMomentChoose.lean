import LevelMomentDisk
/-!
# Coercivity and link-ball constants chosen before the thermal scales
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

structure ComparisonRates (P : Plan l 1) (h ρ J η : ℝ) (p₀ : PhaseConstants) : Prop where
  reserve : 0 < η
  lower : Coercive P h (η+(p₀.κ+2*p₀.c^2))
  price : ballPrice P ρ J ≤ p₀.C
  deep : h ≤ P.y/2
  radius : 0 < ρ
  width : h ≤ ρ/2
  nn : 0 ≤ J

theorem Plan.rates (P : Plan l 1) (hl : 2 ≤ l.val) (sm : Gentle l 1)
    (hy : 0 < ρ) :
    ∃ h₀ η κ, 0 < h₀ ∧ 0 < η ∧ 0 < κ ∧ ∀ h, h ≤ h₀ →
      ∀ (J K A b : ℝ), 0 ≤ J → 0 < K → 0 ≤ A →
      ∃ p₀ : PhaseConstants, ComparisonRates P h ρ J η p₀ ∧
        p₀.κ = κ ∧ p₀.K = K ∧ p₀.A = A ∧ b ≤ p₀.C := by
  obtain ⟨h₀,c,pos,hc,g₀⟩ := P.coercive hl sm
  have z₀ : 0 < c/4 := by positivity
  have z₁ : 0 < c/2 := by positivity
  have z₂ : 0 < √(c/8) := by positivity
  obtain ⟨D₁,price₀⟩ := Forest.prices z₂
  refine ⟨_,_,_,lt_min pos (lt_min (half_pos P.core.width) (half_pos hy)),z₁,z₀,?_⟩
  intro h small J K A b hJ hK hA
  obtain ⟨p₁,lower⟩ := le_min_iff.mp small
  obtain ⟨p₂,p₃⟩ := le_min_iff.mp lower
  let c₁ := max 0 (max b (ballPrice P ρ J))
  let p₀ : PhaseConstants := ⟨K,hK,A,hA,c/4,z₀,c₁,le_max_left _ _,
    √(c/8),z₂,0,le_rfl,D₁,price₀⟩
  refine ⟨p₀,⟨z₁,?_,(le_max_right _ _).trans (le_max_right _ _),p₂,hy,p₃,hJ⟩,
    rfl,rfl,rfl,(le_max_left _ _).trans (le_max_right _ _)⟩
  change Coercive P h (c/2 + (c/4 + 2*(√(c/8))^2))
  rw [Real.sq_sqrt (by positivity),show c/2 + (c/4 + 2*(c/8)) = c by ring]
  exact g₀ h p₁

#print axioms Plan.rates

end YMCS.Level.PureGuard
