import PlateauDirect
/-!
# A cubic polynomial bounds the number of states in the leading cluster
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
def major (x : ℝ) := 2*x-x^(2:ℝ)+2*spread 1 x

lemma major_id (x : ℝ) : major x = 1+(2*x-1)*(x-1)^2 := by
  rw [major,spread,rpow_one,rpow_two]
  ring

lemma one_le_major (p : 1/2 ≤ x) : 1 ≤ major x := by
  rw [major_id]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))

lemma major_nn (p : 0 ≤ x) : 0 ≤ major x := by
  rcases le_total (1/2) x with a|a
  · exact zero_le_one.trans (one_le_major a)
  rw [major,rpow_two]
  exact add_nonneg (by nlinarith) (mul_nonneg (by norm_num) (spread_nn _ p))

lemma major_sum (w : HeatList f X) :
    HasSum (fun j => major (X j)) (2*exp (f 1)-exp (f 2)+
      2*(exp (f (1+2*1))-2*exp (f (1+1))+exp (f 1))) := by
  have y := w.2.2 1 one_pos
  simp only [rpow_one] at y
  exact ((y.mul_left 2).sub (w.2.2 2 two_pos)).add ((spread_sum w one_pos).mul_left 2)

theorem Flat.count (a : Flat f (r:ℝ) B δ) (w : HeatList f X) (l : 3 ≤ B)
    (v : δ ≤ 1/128) : X r < 1/2 := by
  by_contra! h
  have z := major_sum w
  have e := (z.summable.sum_le_tsum (range (r+1))
    (fun j _ => major_nn (w.1 j))).trans_eq z.tsum_eq
  have m : (r:ℝ)+1 ≤ ∑ j ∈ range (r+1), major (X j) := by
    rw [show (r:ℝ)+1 = ∑ _i ∈ range (r+1), (1:ℝ) by simp]
    exact sum_le_sum fun i hi => one_le_major
      (h.trans (w.2.1 (Nat.lt_succ_iff.mp (mem_range.mp hi))))
  have i := abs_le.mp (a 1 ⟨le_rfl,by linarith⟩)
  have j := abs_le.mp (a 2 ⟨by norm_num,by linarith⟩)
  linarith only [m.trans e,a.spread_total one_pos (by linarith),i.2,j.1,v]

#print axioms major_id
#print axioms one_le_major
#print axioms major_nn
#print axioms major_sum
#print axioms Flat.count
end YMCS.Marked.FiniteLevel.Plateau
