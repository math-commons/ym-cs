import SquarePhysical

/-!
# Quadratic cooling above an integer effective count with no spectral splitting hypothesis
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}

lemma fourth_ge (v : Three W d B C)
    (q : HasSum (fun i => W i ^ 4) D) (p : d - B ≤ e) (b : D ≤ B)
    (s : e ≤ 1/8) :
    0 ≤ e ∧ 2*B - d - 12*e^2 ≤ D := by
  have y : 2*C ≤ D+B := by
    refine hasSum_le (fun i => ?_) (v.third.mul_left 2) (q.add v.second)
    nlinarith only [sq_nonneg (W i ^ 2 - W i)]
  have r : C - 2*B + d ≤ e := by linarith only [p,b,y]
  have j : 0 ≤ C - 2*B + d :=
    hasSum_le (fun i => mul_nonneg (v.nn i) (sq_nonneg _)) hasSum_zero v.defect
  obtain ⟨k,m,a⟩ := v.count
  have g : k ≤ d := by
    have z : (k:ℝ) < (d:ℝ)+1 := by linarith only [(abs_le.mp a).2,r,s,p]
    exact Nat.le_of_lt_succ (by exact_mod_cast z)
  have t (i : ℕ) : W (i+d) ≤ 9/4 * (W (i+d)*(W (i+d)-1)^2) := by
    have c : W (i+d) < 1/3 := lt_of_not_ge fun l => by have := (m _).mpr l; omega
    have w : 1 ≤ 9/4*(W (i+d)-1)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left w (v.nn (i+d))]
  have u := (summable_nat_add_iff d).mpr v.first.summable
  have l := (summable_nat_add_iff d).mpr v.defect.summable
  have f : ∑' i, W (i+d) ≤ 9/4*e := by
    refine (u.tsum_le_tsum t (l.mul_left _)).trans ?_
    rw [tsum_mul_left]
    have o := v.defect.summable.sum_add_tsum_nat_add d
    rw [v.defect.tsum_eq] at o
    linarith only [o,r,sum_nonneg (s:=range d)
      (fun i _ => mul_nonneg (v.nn i) (sq_nonneg (W i-1)))]
  have w : ∑' i, W (i+d)^2 ≤ 6*e^2 := by
    have z : ∑' i, W (i+d)^2 ≤ (∑' i, W (i+d))^2 := by
      rw [sq]
      refine hasSum_le ?_ ((summable_nat_add_iff d).mpr v.second.summable).hasSum
        (u.hasSum.mul_right _)
      intro i
      rw [sq]
      exact mul_le_mul_of_nonneg_left (u.le_tsum i (fun _ _ => v.nn _)) (v.nn _)
    exact z.trans ((pow_le_pow_left₀ (tsum_nonneg fun _ => v.nn _) f 2).trans
      (by linarith only [sq_nonneg e]))
  have o := v.second.summable.sum_add_tsum_nat_add d
  rw [v.second.tsum_eq] at o
  have m' : (∑ i ∈ range d, (2*W i^2 - 1)) ≤ ∑ i ∈ range d, W i^4 := by
    exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (W i^2-1)]
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at m'
  have a' := q.summable.sum_le_tsum (range d) (fun i _ => pow_nonneg (v.nn i) 4)
  rw [q.tsum_eq] at a'
  exact ⟨j.trans r,by linarith only [w,o,m',a']⟩

#print axioms fourth_ge

end YMCS.Five.Exterior.Slab.Band
