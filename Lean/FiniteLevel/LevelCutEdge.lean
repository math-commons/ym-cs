import LevelCutSlope
/-!
# Only the outer half of the real radius pays for the displacement error
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Cut
open YMCS.Contour
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {C η r : ℝ}
variable {j : E →L[ℝ] F} {u v : E} {hr : 0 < r}
theorem cutoff (j : E →L[ℝ] F) (hr : 0 < r) (u v x : E) :
    |(shift j u v hr).χ x - 1| * r ≤ 2 * ‖x‖ := by
  change |unit E (dil r x) - 1| * r ≤ _
  by_cases h : ‖x‖ ≤ r/2
  · have e : dil r x ∈ Metric.closedBall (0:E) (unit E).rIn := by
      rw [Metric.mem_closedBall,dist_zero_right,scale hr,div_le_iff₀ hr]
      change ‖x‖ ≤ 1/2*r
      linarith
    rw [(unit E).one_of_mem_closedBall e, sub_self,abs_zero,zero_mul]
    positivity
  rw [abs_of_nonpos (sub_nonpos.mpr (unit E).le_one)]
  have n : 0 ≤ unit E (dil r x) := (unit E).nonneg
  nlinarith

def offset (p : Shift E F) (x : E) := p.motion 1 x - p.q

theorem close (hr : 0 < r) (embed : ∀ x, ‖j x‖ ≤ ‖x‖)
    (tiny : size u v ≤ η*r) (x : E) :
    ‖offset (shift j u v hr) x - j x‖ ≤ (2*η)*‖x‖ := by
  let p := shift j u v hr
  have eq : offset p x - j x = (p.χ x - 1) • p.q := by
    rw [offset,Shift.motion,one_smul,sub_smul,one_smul]
    change j x + p.χ x • p.q - p.q - j x = _
    abel
  have a : 0 ≤ η := nonneg_of_mul_nonneg_left (le_trans
    (by unfold size; positivity) tiny) hr
  rw [eq,norm_smul,Real.norm_eq_abs]
  have t : ‖p.q‖ ≤ η*r := (q_bound embed u v).trans tiny
  refine (mul_le_mul_of_nonneg_left t (abs_nonneg _)).trans ?_
  calc
    _ = η * (|p.χ x - 1| * r) := by ring
    _ ≤ η * (2 * ‖x‖) := mul_le_mul_of_nonneg_left (cutoff _ _ _ _ _) a
    _ = _ := by ring

#print axioms cutoff
#print axioms close

end Cut

end YMCS.Level.PureGuard
