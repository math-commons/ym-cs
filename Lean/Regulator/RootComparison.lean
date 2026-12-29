import JacobianResponse

open Matrix Finset Filter Topology
open scoped Classical
namespace YMCS.Jacobian
noncomputable section
open AbsoluteSeries SpatialCost KernelRows
variable {I M : Type} [Fintype I] [AddCommMonoid M]
  {g : Geometry I M} {X Y Z : Matrix I I (A M)} {q e : ℝ}

variable [DecidableEq I] {L T P Q : Matrix I I (A M)}

theorem root_change (b : Rows g (Y-X) e) (a : 0 ≤ e) (lo : 0 ≤ q) (hi : q ≤ 1/4)
    (f : Rows g L q) (k : Rows g T q)
    (x : (1-L)*(1-L) = 1-X) (y : (1-T)*(1-T) = 1-Y) :
    Rows g (T-L) e := by
  intro i
  let D := fun j => ∑ z, cost (g.edge j z) ((T-L) j z)
  obtain ⟨j,_,t⟩ := exists_max_image univ D ⟨i,mem_univ _⟩
  have r : Rows g (T-L) (D j) := fun z => t z (mem_univ _)
  have s : 0 ≤ D j := sum_nonneg (fun _ _ => SpatialCost.nonneg _ _)
  have m := pair (scale b (1/2)) (difference (X := 0) k f lo r s)
  have u : (1/2:ℝ) • (Y-X) + ((1/2:ℝ) • (0+T*T) - (1/2:ℝ) • (0+L*L)) = T-L := by
    rw [sub_mul,one_mul,mul_sub,mul_one] at x y
    rw [zero_add,zero_add,← smul_sub,← smul_add,
      show Y-X+(T*T-L*L) = (T-L)+(T-L) by
        rw [show X = L+L-L*L by rw [show X = 1 - (1-L-(L-L*L)) from by rw [x]; abel]; abel,
            show Y = T+T-T*T by rw [show Y = 1 - (1-T-(T-T*T)) from by rw [y]; abel]; abel]; abel,← two_smul ℝ,smul_smul]
    norm_num
  rw [u,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at m
  have v : D j ≤ 1/2*e + D j*q := m j
  exact (r i).trans (by nlinarith)

theorem inverse_change (b : Rows g (T-L) e) (a : 0 ≤ e)
    (p : Rows g P 2) (r : Rows g Q 2)
    (x : (1-L)*P = 1) (y : Q*(1-T) = 1) :
    Rows g (Q-P) (4*e) := by
  have z : Q*(T-L)*P = Q-P := by
    rw [show T-L = (1-L)-(1-T) by abel,mul_sub,sub_mul,y,one_mul,mul_assoc,x,mul_one]
  rw [← z]
  exact mono (product (product r b a) p (by norm_num)) (by linarith)

end
end YMCS.Jacobian
