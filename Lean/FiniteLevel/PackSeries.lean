import ArcGate
/-!
# A geometric bound for the generating function of exponent multiplicities
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

def rho (i : ℕ) := ((1:ℝ)/3)^(i+1)

lemma rho_nn (i : ℕ) : 0 ≤ rho i := by unfold rho; positivity
lemma rho_le (i : ℕ) : rho i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma euler (n : ℕ) :
    1/2+rho n*3/2 ≤ ∏ i ∈ range n, (1-rho i) := by
  induction n with
  | zero => norm_num [rho]
  | succ n ih =>
    rw [prod_range_succ]
    have b : rho (n+1) = rho n/3 := by unfold rho; rw [pow_succ _ (n+1)]; ring
    have c : rho n ≤ 1/3 := by
      unfold rho
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (rho_le n)))
    rw [b]
    nlinarith [rho_nn n]

def partialSum (p i : ℕ) := ∑ a ∈ range (p+1), rho i ^ a

lemma partial_nn (p i : ℕ) : 0 ≤ partialSum p i :=
  sum_nonneg (fun _ _ => pow_nonneg (rho_nn i) _)

lemma partial_two (p : ℕ) : ∏ i : Fin p, partialSum p i ≤ 2 := by
  have a : 1/2 ≤ ∏ i : Fin p, (1-rho i) := by
    rw [Fin.prod_univ_eq_prod_range (fun i => 1-rho i)]
    exact le_trans (by linarith [rho_nn p]) (euler p)
  have m (i : Fin p) : partialSum p i * (1-rho i) ≤ 1 := by
    have z := geom_sum_mul (rho i) (p+1)
    unfold partialSum
    linarith [pow_nonneg (rho_nn i) (p+1)]
  have d := mul_le_mul_of_nonneg_left a (show 0 ≤ ∏ i : Fin p, partialSum p i from
    prod_nonneg (fun i _ => partial_nn p i))
  rw [← prod_mul_distrib] at d
  have t := d.trans (prod_le_one (fun i _ => mul_nonneg (partial_nn p i)
    (sub_nonneg.mpr (rho_le _))) fun i _ => m i)
  linarith

#print axioms rho_nn
#print axioms rho_le
#print axioms euler
#print axioms partial_nn
#print axioms partial_two
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
