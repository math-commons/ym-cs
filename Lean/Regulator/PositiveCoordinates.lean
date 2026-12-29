import PositiveRay
import OneLinkTube
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}


open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {a : ℝ} {w₀ : ℕ} {G : Dens (fine l M)} {F : Dens M} {z₀ : ℕ → Level}

open scoped Matrix.Norms.L2Operator
open Real

lemma get_bound (g : SU) (i : Axis) (v : defect g ≤ 1/2) :
    |Angular.get g i| ≤ 2 * √(2 * defect g) := by
  have r : 1/2 ≤ (g.val 0 0).re := by
    rw [defect,trace_fin_two,(quaternion g).1,Complex.add_re,Complex.conj_re] at v
    linarith
  have a : |(g.val 0 0).re⁻¹| ≤ 2 := by
    have p : 0 < (g.val 0 0).re := by linarith
    rw [abs_of_pos (inv_pos.mpr p),inv_le_iff_one_le_mul₀ p]
    linarith
  have z : |(Vacuum.color g.val i).re| ≤ √(2 * defect g) := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (Angular.coords g.val).2 i).trans
      (Real.le_sqrt_of_sq_le (Forest.vector_part g))
  rw [Angular.get,abs_mul]
  exact mul_le_mul a z (abs_nonneg _) (by norm_num)

lemma inverse_ball (p : 0 < β) {g : SU} (w : defect g ≤ β⁻¹) :
    √(2 * defect g) ≤ 2/√β := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,Real.sq_sqrt p.le,div_eq_mul_inv]
  linarith only [w,inv_pos.mpr p]

lemma is_small {s : ℝ} (p : 0 < β) (d : 2/√β < s)
    {V : Field M} (w : ∀ e, defect (V e) ≤ β⁻¹) : Small s V := by
  intro e
  refine lt_of_le_of_lt (le_trans ?_ (inverse_ball p (w e))) d
  exact Real.le_sqrt_of_sq_le (wilson_norm _).le

lemma coord_bound (p : 0 < β) (j : β⁻¹ ≤ 1/2)
    {V : Field M} (w : ∀ e, defect (V e) ≤ β⁻¹) (i : AngleSlot M) :
    |unpack (Vacuum.coord V) i| ≤ 4/√β := by
  refine (get_bound (V i.1) i.2 ((w _).trans j)).trans ?_
  refine (mul_le_mul_of_nonneg_left (inverse_ball p (w i.1)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end Combined

end
end YMCS.Torus.Vacuum.Slice.Continuation
