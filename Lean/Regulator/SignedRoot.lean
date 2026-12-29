import StepConversion
import InheritedStep
import SameBackground

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open Real

def root_entry (i j : Slot l M) := (HighForm.root W.symm) (pulse j.1 j.2) i.1 i.2


lemma apply_root_form (i : Slot l M) (v : Space2 l M) :
    (HighForm.root W.symm) v i.1 i.2 = ∑ j, v j.1 j.2 * root_entry W i j := by
  let p := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℝ) i.2).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Free l M => Colour.Triple) i.1)
  have g : (∑ c, ∑ j, v j c • pulse j c : Space2 l M) = v :=
    superpose (fun j => v j.1 j.2)
  change p ((HighForm.root W.symm) v) = _
  conv_lhs => rw [← g]
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [map_sum,map_smul]
  rfl

lemma signed_root (a : Moment (anchor l M) ((HighForm.root W.symm)) α D)
    (i : Slot l M) (c : Axis) :
    (∑ j, exp (α * dist (loc i) (loc (j,c))) * |root_entry W i (j,c)|) ≤ D := by
  let v := fun j : Free l M => exp (α * dist (loc i) (anchor l M j))
  let t := fun j => if 0 ≤ root_entry W i (j,c) then v j else -v j
  let X : Space2 l M := WithLp.toLp 2 fun j => t j • unitAxis c
  have b (j) : ‖X j‖ ≤ exp (α * dist (anchor l M i.1) (anchor l M j)) * 1 := by
    change ‖t j • unitAxis c‖ ≤ _
    rw [norm_smul,axis_norm]
    simp only [t]
    split <;> simp [v,loc,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have g := (PiLp.norm_apply_le _ i.2).trans (a i.1 X 1 b)
  rw [mul_one,Real.norm_eq_abs,apply_root_form W i X,Fintype.sum_prod_type] at g
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans g)
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_eq_single c]
  · change v j * |root_entry W i (j,c)| = (t j • unitAxis c) c * _
    rw [PiLp.smul_apply,smul_eq_mul,unitAxis,PiLp.single_eq_same,mul_one]
    unfold t
    split
    · rename_i e; rw [abs_of_nonneg e]
    rename_i e
    rw [abs_of_neg (lt_of_not_ge e),neg_mul,mul_neg]
  · intro k _ e
    change (t j • unitAxis c) k * _ = _
    simp [unitAxis,e]
  simp

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
