import LoopTimeMultiplicity
/-!
# Scaling the total-action truncation with the number of distinct temporal plaquettes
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
variable {c D H T t R : ℝ} {S : Finset (Place N)} {q : Weight N}

def priceAt (c : ℝ) (S : Finset (Place N)) := (c + Real.log 4) * S.card + 1

lemma price_min (u : 0 ≤ c) (S : Finset (Place N)) : 1 ≤ priceAt c S := by
  have h := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  unfold priceAt
  exact le_add_of_nonneg_left (by positivity)

lemma retained_price (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (u : Funded N β k D c) (S : Finset (Place N)) (n : ℕ) :
    Controlled β k (rate n) (retain β (priceAt c S + n) S - 1) := by
  rw [retain,sub_right_comm,sub_self,zero_sub]
  apply (action_tail d b p u S _).neg.mono
  rw [← Real.exp_log (show (0:ℝ) < 4 by norm_num)] -- only the numerical factor
  rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
  have e : -(priceAt c S+(n:ℝ)) + (S.card:ℝ)*(c+Real.log 4) = -(n:ℝ)-1 := by
    unfold priceAt
    ring
  rw [e]
  refine (Real.exp_le_exp.mpr (sub_le_self _ zero_le_one)).trans ?_
  rw [show -(n:ℝ) = n*(-1:ℝ) by ring,Real.exp_nat_mul]
  have h : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  exact pow_le_pow_left₀ (Real.exp_pos _).le h _

def Under (β : ℝ) (S : Finset (Place N)) (T : ℝ) (q : Weight N) :=
  ∀ U, q U ≠ 0 → β/2 * action S U < T

lemma under_band (x : t ≤ T) (S : Finset (Place N)) :
    Under β S T (retain β T S - retain β t S) := by
  intro U h
  rw [ContinuousMap.sub_apply] at h
  by_cases y : retain β T S U = 0
  · exact (retained (show retain β t S U ≠ 0 from fun w => h (by rw [y,w,sub_self]))).trans_le x
  exact retained y

theorem total_bound (C : Spatial N) (Y : List (Layer N 2)) (u : 0 < β)
    (p : 0 < H) (y : mass C ≤ H) (a : 0 < T) (w : Under β (visits C).toFinset T q)
    (h : Controlled β k R q) :
    ‖mean β k (square C Y * q)‖ ≤ 1152*H/β * T * R := by
  let d := Real.sqrt (4 * H * T / β)
  have e : Strip (insertion C 0) (insertion C 1) d q := by
    intro U z
    apply Real.le_sqrt (norm_nonneg _) (by positivity) |>.mpr
    have v := w U z
    have j : 0 ≤ action (visits C).toFinset U :=
      sum_nonneg fun _ _ => mark_nn _ _ _
    refine (trace_action U C).trans ((mul_le_mul_of_nonneg_right y (by positivity :
      0 ≤ 2 * action (visits C).toFinset U)).trans ?_)
    rw [le_div_iff₀ u]
    linarith only [mul_lt_mul_of_pos_left v p]
  refine (thin (by unfold d; positivity) e (insertion_real _ _) (insertion_real _ _) h Y).trans_eq ?_
  unfold d
  rw [Real.sq_sqrt (by positivity)]
  ring

end Ribbon

#print axioms Ribbon.price_min
#print axioms Ribbon.retained_price
#print axioms Ribbon.under_band
#print axioms Ribbon.total_bound

end YMCS.Torus.WilsonLoop.Time
