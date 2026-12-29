import UniformAngleBall
import ContinuedOutput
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

def unpack (a : Space M) : AngleSlot M → ℝ := fun i => a i.1 i.2

def divide (z : ℝ) (a : Space M) := z⁻¹ • unpack a

lemma assemble_unpack (a : Space M) : assemble M (unpack a) = a := rfl

lemma divide_read {z : ℝ} (p : 0 < z) (a : Space M) : assemble M (z • divide z a) = a := by
  rw [divide,smul_inv_smul₀ p.ne',assemble_unpack]

theorem divide_small {z : ℝ} (p : 0 < z) {a : Space M} (h : ‖a‖ < z) :
    ‖divide z a‖ < 1 := by
  rw [divide,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos p,inv_mul_lt_iff₀ p,mul_one]
  exact (pi_norm_lt_iff p).mpr fun i => (field_box p).mp h i.1 i.2

lemma divide_regular (z : ℝ) (a : Space M) : ContDiffAt ℝ ω (divide z) a := by
  have c : ContDiffAt ℝ ω unpack a := by
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mp
      (contDiffAt_pi.mp (contDiffAt_id (𝕜 := ℝ) (n := ω) (x := a)) i.1) i.2
  exact (contDiffAt_const (c := z⁻¹)).smul c

def continued (X : Slot l M → OutputSeries M) (z t : ℝ) (a : Space M) :=
  z • vector (out X (divide (z*t) a))

theorem continued_regular (a : Space M) (p : 0 < b*t) (h : ‖a‖ < b*t) :
    ContDiffAt ℝ ω (continued X b t) a :=
  (contDiffAt_const (c := b)).smul ((vector_regular (l := l) (M := M) _).comp _
    ((out_regular (X := X) (divide_small p h)).comp _ (divide_regular _ a)))

lemma pair_right (p : 0 < σ*b*t) (a : Space M) (x : Slot l M → ℝ) :
    pair σ b t (divide (σ*b*t) a) x = (a,(σ*b) • vector x) := by
  rw [pair,← map_smul,divide_read p]

end
end YMCS.Torus.Vacuum.Slice.Continuation
