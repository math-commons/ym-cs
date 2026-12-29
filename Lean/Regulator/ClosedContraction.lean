import CenterTail
import GaugeDetector
import UniformFeed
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
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}


variable {I J : Type} [Fintype I] [Fintype J]

lemma unit_box {w : J → ℝ} (h : ‖w‖ ≤ 1) : Propagation.Box w :=
  fun i => by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm w i).trans h

def realRead (G : J → Series I) (v : I → ℝ) := fun i => (evaluateReal (G i) v).re

omit [Fintype J] in
theorem scalar_contraction {G : Series I} (n : ‖G‖ ≤ 1)
    (h : entry 0 G = 0) {v : I → ℝ} (hv : ‖v‖ ≤ 1) :
    ‖evaluateReal G v‖ ≤ ‖v‖ := by
  have z : Starts 1 G := by
    intro m p
    have e : deg m = 0 := by omega
    have t := YMCS.Ward.Scalar.slots_sum m
    rw [card_eq_zero.mp e,sum_empty] at t
    rwa [← t]
  by_cases f : v = 0
  · subst v
    have b := unit_box (J := I) (w := 0) (by simp)
    rw [eval_eq _ _ b,read_zero _ b,h,norm_zero,norm_zero]
  have p : 0 < ‖v‖ := norm_pos_iff.mpr f
  let w := ‖v‖⁻¹ • v
  have g : ‖v‖ • w = v := smul_inv_smul₀ p.ne' v
  have e : ‖w‖ ≤ 1 := by
    rw [show w = ‖v‖⁻¹ • v from rfl,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ p.ne']
  have a := ray_bound w (unit_box e) G 1 (show |‖v‖| ≤ 1 by rwa [abs_norm])
  have c : Propagation.Box (‖v‖ • w) := by rw [g]; exact unit_box hv
  rw [starts_iff.mp z,on_ray w G _ c,← eval_eq _ _ c,g,abs_norm,pow_one] at a
  exact a.trans (mul_le_of_le_one_right p.le n)

theorem stays {G : J → Series I} (n : ∀ i, ‖G i‖ ≤ 1) (h : ∀ i, entry 0 (G i) = 0)
    {v : I → ℝ} (hv : ‖v‖ ≤ 1) : ‖realRead G v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (scalar_contraction (n i) (h i) hv)

end
end YMCS.Torus.Vacuum.Slice.Continuation
