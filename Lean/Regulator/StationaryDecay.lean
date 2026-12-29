import WeightedResponse

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)

variable (W : Form (bare l M τ (normalizedAction β A) 1 1))

variable {m K α : ℝ} (d : Decay m K α) (u : LocalForce B W m K)
open Real


def responseCost (l : ℕ+) (τ m K α : ℝ) :=
  rowBound l m K α ^ 2 * (exp (α * 13) * Real.sqrt (K * (4 / τ)))

include d u ht in
theorem decay_column (a : Reach (anchor l M) W.op 26) (x : Site M) (v : Space M)
    (f : focused v x) (unit : angular (vel v) ≤ 1) (i : Free l M) :
    exp (α * dist (anchor l M i) (corner l M x)) * ‖response B v i‖ ≤
      responseCost l τ m K α := by
  have k := d.k
  have hp := d.e
  have b := u.force_size v
  have t : ‖W.op (response B v)‖ ≤ Real.sqrt (K * (4/τ)) := by
    apply Real.le_sqrt_of_sq_le
    exact b.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith : 4 * angular (vel v) ≤ 4) ht.le) k.le)
  refine weighted_inverse d u.control a _ _ ?_ i
  intro j
  rcases le_or_gt (dist (anchor l M j) (corner l M x)) 13 with h|h
  · exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hp.le))
      ((PiLp.norm_apply_le _ j).trans t) (norm_nonneg _) (exp_pos _).le
  · rw [u.support x v f j h,norm_zero,mul_zero]
    positivity

def probe (x : Site M) (i c : Axis) : Space M :=
  fun e k => if x = e.1 ∧ i = e.2 ∧ c = k then 1 else 0

lemma probe_focus (x : Site M) (i c : Axis) : focused (probe x i c) x := by
  intro e h
  ext
  simp [probe,Ne.symm h]

lemma unit_probe (x : Site M) (i c : Axis) :
    angular (vel (probe x i c)) = 1 := by
  simp only [angular,Schur.links,Vacuum.components,vel,color_algebra,Complex.normSq_ofReal]
  have q (a b : Axis) (z : Site M) :
      (probe x i c (z,b) a * probe x i c (z,b) a) =
        if x = z then (if i = b then (if c = a then 1 else 0) else 0) else 0 := by
    simp [probe,ite_and]
    split_ifs <;> rfl
  simp [q]


end
end YMCS.Torus.Vacuum.Slice
