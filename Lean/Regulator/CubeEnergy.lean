import CubeOffsets
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold

def charge (U : Field M) (x : Site M) :=
  ∑ i, ∑ j, defect (face U x i j)

lemma charge_nn (U : Field M) (x : Site M) : 0 ≤ charge U x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => db _

def cost (U : Field M) (x : Site M) (K : ℕ) :=
  2 * ∑ z : Code K, charge U (x + delta M z)

lemma cost_nn (U : Field M) (x : Site M) (K : ℕ) : 0 ≤ cost U x K :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => charge_nn _ _)

theorem cost_near (U : Field M) (x : Site M) (K : ℕ) :
    near U x K (Real.sqrt (cost U x K)) := by
  intro w a i j
  obtain ⟨z,d⟩ := reach_code U x a
  rw [d,Real.le_sqrt (norm_nonneg _) (cost_nn _ _ _),wilson_norm]
  let y := x + delta M z
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans ?_ (single_le_sum (f := fun z => charge U (x+delta M z))
    (fun _ _ => charge_nn _ _) (mem_univ z))
  exact (single_le_sum (f := fun b => defect (face U y i b))
    (fun _ _ => db _) (mem_univ j)).trans (single_le_sum
      (f := fun c => ∑ b, defect (face U y c b)) (fun _ _ =>
        sum_nonneg fun _ _ => db _) (mem_univ i))

theorem cost_sum (U : Field M) (K : ℕ) :
    (∑ x, cost U x K) = 4 * (2*(K:ℝ)+1)^3 * energy U := by
  have v (z : Code K) : (∑ x, charge U (x+delta M z)) = 2 * energy U := by
    rw [Fintype.sum_equiv (Equiv.addRight (delta M z))
      (fun x => charge U (x+delta M z)) (charge U) (fun _ => rfl)]
    simp only [charge,twice,← mul_sum]
    rfl
  simp only [cost,← mul_sum]
  rw [sum_comm]
  simp only [v,sum_const,card_univ,nsmul_eq_mul,Code,Fintype.card_fun,Fintype.card_fin]
  push_cast
  ring
end Fold

end
end YMCS.Torus.Vacuum.Forest
