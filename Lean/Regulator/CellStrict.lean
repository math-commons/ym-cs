import CellPartition
import TorusLimit
set_option autoImplicit false
namespace YMCS.Torus
open Bridge.Plane
noncomputable section

theorem singlet_lower (N : Shape) {β : ℝ} (p : 0 ≤ β) (k : ℤ) :
    Z N β k = ↑(Z N β k).re ∧
      Real.exp (-(10*β*((N 0).val:ℝ)*(N 1).val*(N 2).val)) ≤ (Z N β k).re := by
  obtain ⟨a,b⟩ := partition_lower p N k
  refine ⟨a,le_trans (le_of_eq ?_) b⟩
  simp only [sliceCost,bondCost,floorCost,Edge,Base,Fintype.card_prod,Fintype.card_fin,
    ZMod.card,← Real.exp_nat_mul,← Real.exp_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

theorem strict_trace (N : Shape) {β : ℝ} (p : 0 ≤ β) (k : ℤ) :
    Z N β k = ↑(Z N β k).re ∧ 0 < (Z N β k).re := by
  obtain ⟨a,b⟩ := singlet_lower N p k
  exact ⟨a,(Real.exp_pos _).trans_le b⟩

theorem positive_trace (k : ℤ) : PositiveTrace k :=
  fun N _ _ h => strict_trace N h.le k

end
end YMCS.Torus
