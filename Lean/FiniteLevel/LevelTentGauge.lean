import LevelTentBudget
/-!
# An adaptive gauge for every anchor with uniform weighted link bounds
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

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

namespace Tent
theorem adapted (ha : 0 < a) (hr : 0 < r) (small : Small r V) (x : Site M)
    (wide : ∀ i, 4*n ≤ (M i).val) :
    ∃ g : Frames M, Small (3*r) (rotate g V) ∧ ∀ e : Site M × Axis,
      (op.d ((rotate g V) e) 1)^2 ≤ exp (12*a*dist (locate x) (locate e.1)) *
        bound a r n (charge V x a) := by
  have hb := charge_nn V x a
  obtain ⟨m,mn,fit,low⟩ := choose_radius ha r n hb
  have big (U : Field M) (q₀ : Small (3*r) U) (e : Site M × Axis)
      (far : (m:ℝ) ≤ dist (locate x) (locate e.1)) :
      (op.d (U e) 1)^2 ≤ exp (12*a*dist (locate x) (locate e.1)) *
        bound a r n (charge V x a) :=
    (pow_le_pow_left₀ (norm_nonneg _) (q₀ e).le 2).trans (outer ha hb low far)
  by_cases ms : 0 < m
  · have w₀ (i) := (Nat.mul_le_mul_left 4 mn).trans (wide i)
    have e₀ := extended small (Real.sqrt_nonneg _) (neighborhood V x m ha)
      ((fit ms).trans_eq (abs_of_pos hr))
    refine ⟨_,e₀,?_⟩
    rintro ⟨y,i⟩
    let d₀ := dist (locate x) (locate y)
    by_cases above : (m:ℝ) ≤ d₀
    · exact big _ e₀ _ above
    have hj : (↑⌊d₀⌋₊ : ℝ) ≤ d₀ := Nat.floor_le dist_nonneg
    have lt : ⌊d₀⌋₊ < m := by exact_mod_cast (hj.trans_lt (lt_of_not_ge above))
    have near₀ : Close x y ⌊d₀⌋₊ := fun j => Nat.le_floor
      (((actualGrid M).axis x y j).trans_eq (dist_comm _ _))
    have v₀ := interior near₀ i w₀ lt (Real.sqrt_nonneg _) (neighborhood V x _ ha)
    exact (pow_le_pow_left₀ (norm_nonneg _) v₀ 2).trans (inner ha hb r n hj)
  refine ⟨1,?_⟩
  rw [neutral]
  have z₀ : Small (3*r) V := small_mono small (by linarith)
  exact ⟨z₀,fun e => big _ z₀ e (by simp [Nat.eq_zero_of_not_pos ms,dist_nonneg])⟩

#print axioms adapted

end Tent

end YMCS.Level.PureGuard
