import JointStep
/-!
# A deficit in the total mass cools the entire elementary symmetric sum
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Collective
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Recenter Arc
theorem selection (a : ∀ i, 0 ≤ w i) (b : 1 ≤ s) (p : ℕ) (S : Finset ℕ)
    (e : ∑ j ∈ S, w j ≤ C) :
    elem (fun i => w i ^ s) p S ≤ factor s p (∑ j ∈ S, w j)*C^p := by
  have c := (sum_nonneg (s:=S) fun i _ => a i).trans e
  induction p generalizing S with
  | zero =>
    rw [elem,pow_zero,mul_one,Nat.cast_zero,factor,one_le_exp_iff]
    have v := sum_nonneg (s:=S) fun i _ => a i
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  | succ p ih =>
    let A := factor s ((p:ℝ)+1) (∑ j ∈ S, w j)
    have u : 0 < A := exp_pos _
    have k (i : ℕ) (v : i ∈ S) :
        w i ^ s * elem (fun i => w i ^ s) p (S.erase i) ≤ A*w i*C^p := by
      have y : ∑ j ∈ S.erase i, w j ≤ C := by linarith only [add_sum_erase S w v,e,a i]
      refine (mul_le_mul_of_nonneg_left (ih (S.erase i) y) (rpow_nonneg (a i) _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (erase_factor _ a b S i v p) (by positivity)
    rw [elem,Nat.cast_succ]
    refine (div_le_self (sum_nonneg fun i _ => mul_nonneg (rpow_nonneg (a i) _)
      (elem_nn (fun j => rpow_nonneg (a j) _) _ _)) (by simp)).trans ?_
    refine (sum_le_sum k).trans ?_
    rw [← sum_mul,← mul_sum,pow_succ']
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e u.le)
      (pow_nonneg c p)).trans_eq (mul_assoc _ _ _)

#print axioms selection
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
