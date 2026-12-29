import CenterAlphabet

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A)

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution
variable (j : Free l M) (k : Axis)


def rawMark (l : ℕ+) (M : Shape) (i : AngleSlot M) := corner l M i.1.1

variable {r ρ : ℝ} (h : 0 ≤ r) (p : 0 ≤ ρ)

def centerWeight (h : 0 ≤ r) := w (rawMark l M) h {anchor l M j}

def responseLine (ρ : ℝ) : OutputSeries M :=
  ∑ x, ∑ i, ∑ c, letter ((x,i),c) (ρ • componentCL j k (response B (probe x i c)))

theorem line_read (ρ : ℝ) (v : AngleSlot M → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    evaluate (unitPoint v hv) (responseLine B j k ρ) =
      ρ • componentCL j k (response B (assemble M v)) := by
  rw [responseLine,assemble_sum]
  simp only [map_sum,map_smul,letter_eval,smul_sum,Complex.real_smul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

include p
lemma letter_le (x : Site M) (i c : Axis) :
    cost (centerWeight j h)
      (letter ((x,i),c) (ρ • componentCL j k (response B (probe x i c)))) ≤
    ρ * (Real.exp (r * dist (anchor l M j) (corner l M x)) * ‖response B (probe x i c) j‖) := by
  rw [letter,atomCost,norm_smul,Real.norm_eq_abs,abs_of_nonneg p,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ p
  have e : (centerWeight j h).val (Finsupp.single ((x,i),c) 1) =
      Real.exp (r * dist (anchor l M j) (corner l M x)) := by
    simp [centerWeight,w,rawMark,Finsupp.support_single,Metric.diam_pair]
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change ‖(↑(response B (probe x i c) j k):ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact PiLp.norm_apply_le _ _

theorem line_price : cost (centerWeight j h) (responseLine B j k ρ) ≤
    ρ * derivativeRow (response B) r j := by
  simp only [responseLine,derivativeRow,mul_sum]
  refine (sumCost _ _ _).trans (sum_le_sum fun x _ => ?_)
  refine (sumCost _ _ _).trans (sum_le_sum fun i _ => ?_)
  exact (sumCost _ _ _).trans (sum_le_sum fun c _ => letter_le B j k h p x i c)


end
end YMCS.Torus.Vacuum.Slice
