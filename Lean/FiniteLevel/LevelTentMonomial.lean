import LevelTentGauge
/-!
# A localized color cancellation charged to the actual monomial support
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

namespace Tent
theorem spatial_mon (hr : 0 < r) (T : OutputSeries M) (x : Site M) (m : AngleSlot M →₀ ℕ)
    {z : Fin 4 → Config M} (hb : 0 ≤ b) (hz : ∀ p i, ‖z p i‖ ≤ 1)
    (e : ∀ i, ∑ p, z p i = 0)
    (sp : ∀ p i, ‖z p i‖^2 ≤ exp (r * dist (locate x) (fineMark M i)) * b) :
    ‖∑ p, (Hol.mon T m (z p) - Hol.mon T m 0)‖ ≤
      4*b*((w (fineMark M) hr.le {locate x}).val m * ‖entry m T‖) := by
  let z₀ (p : Fin 4) (i : AngleSlot M) := if i ∈ m.support then z p i else 0
  let W := (w (fineMark M) hr.le {locate x}).val m
  have hW : 0 ≤ W := SpatialCost.pos _ _
  have eq (p : Fin 4) : Hol.mon T m (z p) = Hol.mon T m (z₀ p) := by
    refine congrArg (entry m T * ·) (prod_congr rfl ?_)
    intro i hi
    simp only [z₀,if_pos (mem_sigma.mp (show i ∈ m.support.sigma _ from hi)).1]
  have n₀ (i) : ∑ p, z₀ p i = 0 := by
    simp only [z₀]
    split <;> simp [e]
  have a₁ (p i) : ‖z₀ p i‖ ≤ min 1 (√(W*b)) := by
    by_cases h : i ∈ m.support
    · simp only [z₀,if_pos h]
      refine le_min (hz _ _) (Real.le_sqrt_of_sq_le ((sp p i).trans ?_))
      let U := ({locate x} : Set _) ∪ fineMark M '' (m.support : Set _)
      have inner : fineMark M i ∈ U := Or.inr ⟨i,h,rfl⟩
      have near : locate x ∈ U := Or.inl rfl
      have y₀ := Metric.dist_le_diam_of_mem (Set.toFinite U).isBounded near inner
      exact mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left y₀ hr.le)) hb
    simp only [z₀,if_neg h,norm_zero]
    positivity
  simp only [eq]
  refine (centered_mon m T (by positivity) (min_le_left _ _) a₁ n₀).trans ?_
  have y₀ := pow_le_pow_left₀ (show 0 ≤ min 1 (√(W*b)) by positivity) (min_le_right _ _) 2
  rw [Real.sq_sqrt (by positivity)] at y₀
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y₀
    (by norm_num : (0:ℝ) ≤ 4)) (norm_nonneg _)).trans_eq ?_
  unfold W
  ring

#print axioms spatial_mon

end Tent

end YMCS.Level.PureGuard
