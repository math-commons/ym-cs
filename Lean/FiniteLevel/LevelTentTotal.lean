import LevelTentRow
/-!
# Sum of the local adaptive bounds with exact periodic cost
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
theorem total_bound (V : Field M) (ha : 0 < a) (r : ℝ) (n : ℕ) :
    ∑ x, bound a r n (charge V x a) ≤ 9 * exp (12*a) *
      (fee a * (Mixed.volume a * (4*energy V)) +
         Forest.count M * (exp (-(12*a*n)) * r^2)) := by
  unfold bound target
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (bill V ha) (fee_pos ha).le) _) (by positivity)

def localPrice (ρ J t : ℝ) :=
  (2/ρ)^2 * (9*exp t) * J * (fee (t/12) * Mixed.volume (t/12) * 4 + 1) + J

theorem aggregate (V : Field M) (ht : 0 < t) (hJ : 0 ≤ J)
    (hr : 0 < r) (hr₁ : 3*r ≤ 1) (hy : 0 < ρ) (period : k*exp (-(t*n)) ≤ 1)
    (enough : localPrice ρ J t ≤ b) :
    (2/ρ)^2 * (∑ x, bound (t/12) r n (charge V x (t/12))) * (J*k) +
        Forest.count M * J ≤ b*k*energy V + b*Forest.count M := by
  let F := fee (t/12) * Mixed.volume (t/12) * 4
  let C := (2/ρ)^2 * (9*exp t) * J
  have ha : 0 < t/12 := by positivity
  have hv := Mixed.volume_nonneg ha
  have hf := fee_pos ha
  have fn : 0 ≤ F := by unfold F; positivity
  have cn : 0 ≤ C := by unfold C; positivity
  change C*(F+1)+J ≤ b at enough
  have x₀ : C*F ≤ b := by linarith only [enough,cn,hJ]
  have x₁ : C+J ≤ b := by linarith only [enough,mul_nonneg cn fn]
  have tt := total_bound V ha r n
  rw [show 12*(t/12) = t by ring] at tt
  have v₀ := (Forest.count_pos M).le
  have r₁ : r^2 ≤ 1 := by nlinarith only [hr,hr₁]
  have z₀ := mul_le_one₀ period (sq_nonneg r) r₁
  refine (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left tt (sq_nonneg (2/ρ))) (show 0 ≤ J*(k:ℝ) by positivity))
    (Forest.count M*J)).trans ?_
  calc
    _ = (C*F)*k*energy V + (C*(k*exp (-(t*n))*r^2)+J)*Forest.count M := by
      unfold C F
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right x₀ (by positivity)) (energy_nonneg V))
      (mul_le_mul_of_nonneg_right (le_trans (add_le_add_left
        (show C*(k*exp (-(t*n))*r^2) ≤ C by
          exact mul_le_of_le_one_right cn z₀) _) x₁) v₀)

#print axioms total_bound
#print axioms aggregate

end Tent

end YMCS.Level.PureGuard
