import QuotientTrack
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

lemma det_present (w : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    {u : AngleSlot M → ℝ} (h : ‖u‖ ≤ p.c) (i : LawIndex) :
    detPair (leftLevel k i) (rightLevel k i) (expPoint p.t u) ≠ 0 := by
  have v (j : ℤ) : determinant j (expPoint p.t u) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [Forest.WilsonBall.det_norm]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (nonsingular (small_entry w h)))
  exact mul_ne_zero (v _) (v _)

lemma shift_algebra {X Y A C B D E : ℂ} (hB : B ≠ 0) (hD : D ≠ 0) (hE : E ≠ 0) :
    (A*Complex.exp (-C+X)*D / (B*Complex.exp (-C+Y))) / (E*D/E) =
      (A/B) * Complex.exp (X-Y) := by
  rw [mul_div_cancel_left₀ _ hE,Complex.exp_add,Complex.exp_add,Complex.exp_sub]
  field_simp [Complex.exp_ne_zero]

lemma shift_law (i : LawIndex) (g : detPair (leftLevel k i) (rightLevel k i) U ≠ 0)
    {X Y A C B : ℂ} (h : B ≠ 0)
    (u : component J i U = A*Complex.exp (-C+X)*detPair (leftLevel k i) (rightLevel k i) U)
    (v : component J .empty U = B*Complex.exp (-C+Y)*detPair (leftLevel k .empty) (rightLevel k .empty) U) :
    shiftRatio F k J i U = (A/B)*Complex.exp (X-Y) := by
  rw [shiftRatio,u,v,initial_product,initial_product,show
    detPair (leftLevel k .empty) (rightLevel k .empty) U = 1 by
      simp only [leftLevel,rightLevel,detPair,det_zero,mul_one],mul_one,mul_one]
  exact shift_algebra h g (Complex.ofReal_ne_zero.mpr (gauge_pos _ _).ne')

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
