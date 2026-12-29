import NoiseMarginal
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ : ℝ}

def spikes (s ρ : ℝ) (U : Field (fine l M)) (V : Field M) :=
  ∑ e, kernel l M s U V * score s e (V * (predict l M U)⁻¹) * exp (-(s/2*ρ))

lemma spike_int (s ρ : ℝ) (U : Field (fine l M)) (e : Site M × Axis) :
    Integrable (fun V => kernel l M s U V * score s e (V * (predict l M U)⁻¹) *
      exp (-(s/2*ρ))) (prior M) := by
  have a : Continuous (fun V => V * (predict l M U)⁻¹) := by fun_prop
  have b := ((cont_std s).comp a).div_const (normal s ^ Fintype.card (Site M × Axis))
  exact ((((b.mul ((score_cont s e).comp a)).mul continuous_const)).integrable_of_hasCompactSupport
    (.of_compactSpace _))

lemma spikes_int (s ρ : ℝ) (U : Field (fine l M)) :
    Integrable (spikes s ρ U) (prior M) :=
  integrable_finsetSum _ (fun i _ => spike_int s ρ U i)

def noiseCost (M : Shape) (s ρ : ℝ) := 3*count M * (normal (s/2) / normal s) * exp (-(s/2*ρ))

theorem spikes_avg (s ρ : ℝ) (U : Field (fine l M)) :
    (∫ V, spikes s ρ U V ∂prior M) = noiseCost M s ρ := by
  unfold spikes noiseCost
  rw [integral_finsetSum _ (fun i _ => spike_int s ρ U i)]
  simp only [integral_mul_const,conditional_score,sum_const,card_univ,nsmul_eq_mul,count_link]
  ring

theorem spikes_pay (p : 0 ≤ s) (U : Field (fine l M)) (V : Field M)
    (e : Site M × Axis) (k : ρ < defect ((V * (predict l M U)⁻¹) e)) :
    kernel l M s U V ≤ spikes s ρ U V := by
  have q := Cut.kernel_nn s U V
  unfold spikes
  refine le_trans (b := kernel l M s U V * score s e (V * (predict l M U)⁻¹) * exp (-(s/2*ρ))) ?_ ?_
  swap
  · exact single_le_sum (f := fun i => kernel l M s U V * score s i (V * (predict l M U)⁻¹) * exp (-(s/2*ρ))) (fun i _ => mul_nonneg (mul_nonneg q (exp_pos _).le) (exp_pos _).le) (mem_univ e)
  rw [mul_assoc,score,← exp_add]
  exact le_mul_of_one_le_right q (one_le_exp_iff.mpr (by
    linarith only [mul_le_mul_of_nonneg_left k.le p]))

end
end YMCS.Torus.Vacuum.Forest
