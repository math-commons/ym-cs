import LevelTentReach
/-!
# Exponential slack pays for the entire quadratic transport cost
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
def fee (a : ℝ) := (4/a)^4 * exp (4*a)

lemma fee_pos (ha : 0 < a) : 0 < fee a := by unfold fee; positivity

theorem payment {b : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (j : ℕ) :
    ((6*(j:ℝ)+1)^2 * cap a j b)^2 ≤ exp (12*a*j) * (fee a * b) := by
  let v₀ := 6*(j:ℝ)+1
  have h₀ : 0 < v₀ := by unfold v₀; positivity
  have e : v₀ ≤ 4/a * exp (a*v₀/4) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [Real.add_one_le_exp (a*v₀/4)]
  rw [mul_pow,cap,Real.sq_sqrt (by positivity),← pow_mul]
  calc
    _ ≤ (4/a * exp (a*v₀/4))^4 * (exp (a*(6*j+3))*b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le e 4) (by positivity)
    _ = _ := by
      rw [mul_pow,← Real.exp_nat_mul]
      unfold fee
      have h₁ : exp ((4:ℕ)*(a*v₀/4)) * exp (a*(6*j+3)) =
          exp (12*a*j) * exp (4*a) := by
        rw [← exp_add,← exp_add]
        unfold v₀
        norm_num
        ring_nf
      linear_combination (4/a)^4*b*h₁

#print axioms payment

end Tent

end YMCS.Level.PureGuard
