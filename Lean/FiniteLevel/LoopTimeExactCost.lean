import LoopTimeCosts
/-!
# The signed one-step upper bound from ribbon multiplicity and support size
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

open Vacuum.Forest LocalDet Near Layer Mirror
variable {D H c : ℝ}

theorem exact_cost (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D) (u : Funded N β k D c)
    (C : Spatial N) (Y : List (Layer N 2)) (v : 0 < H) (y : mass C ≤ H) :
    ‖mean β k (square C Y)‖ ≤ (6*priceAt c (visits C).toFinset+8) * (1152*H/β) := by
  let S := (visits C).toFinset
  let q := fun n : ℕ => retain β (priceAt c S + n) S
  let g := fun n => mean β k (square C Y * q n)
  have h : 0 < β := by linarith
  have e : 0 ≤ 1152*H/β := by positivity
  have w : 1 ≤ priceAt c S := price_min u.1 S
  have z (n : ℕ) : 0 < priceAt c S + n :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le w) (Nat.cast_nonneg _)
  have t (n : ℕ) : Controlled β k (rate n) (q n - 1) := retained_price d b p u _ n
  refine geometric_bound g _ e w ?_ ?_ ?_
  · have a := (t 0).sub (controlled_one d _ _).neg
    rw [sub_neg_eq_add,sub_add_cancel,rate,pow_zero,one_add_one_eq_two] at a
    refine (total_bound C Y h v y (z 0) (fun _ k => retained k) a).trans_eq ?_
    ring
  · intro n
    rw [show g (n+1)-g n = mean β k (square C Y * (q (n+1)-q n)) by rw [mul_sub,map_sub]]
    have a := (t (n+1)).sub (t n)
    rw [sub_sub_sub_cancel_right] at a
    have m : priceAt c S + n ≤ priceAt c S + (↑(n+1:ℕ):ℝ) := by push_cast; linarith
    exact (total_bound C Y h v y (z (n+1)) (under_band m S) a).trans (combine w e)
  intro n
  rw [show g n - mean β k (square C Y) = mean β k (square C Y * (q n-1)) by
    rw [mul_sub,mul_one,map_sub]]
  exact (t n).square _ _ _

def Multiplicity (C : Spatial N) (m : ℕ) :=
  ∀ e ∈ (visits C).toFinset, (visits C).count e ≤ m

def Simple (C : Spatial N) := Multiplicity C 1

lemma mass_repeated (C : Spatial N) {m : ℕ} (h : Multiplicity C m) :
    mass C ≤ (m:ℝ) * (C.word.length:ℝ) := by
  have e : (C.word.length:ℝ) = ∑ x ∈ (visits C).toFinset, ((visits C).count x:ℝ) := by
    rw [← Nat.cast_sum,Multiset.toFinset_sum_count_eq,visits,occurrences_card]
  rw [mass,e,mul_sum]
  refine sum_le_sum fun i v => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i v) (Nat.cast_nonneg _)

lemma mass_simple (C : Spatial N) (h : Simple C) : mass C ≤ C.word.length := by
  simpa only [Nat.cast_one,one_mul] using mass_repeated C h

end Ribbon

#print axioms Ribbon.exact_cost
#print axioms Ribbon.mass_repeated
#print axioms Ribbon.mass_simple

end YMCS.Torus.WilsonLoop.Time
