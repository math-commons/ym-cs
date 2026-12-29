import ArcGrid
/-!
# An explicit sample count and budget for one spatial direction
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

namespace Arc
open Metric

def span (R : ℝ) := 1/(2*R^2)
def count (R D : ℝ) := ⌈2*R*(D+1)⌉₊
def delta (R D : ℝ) := span R / count R D
def expense (R D : ℝ) := D + ((count R D:ℝ)+1)*log (2/delta R D)

lemma span_pos (a : 4 ≤ R) : 0 < span R := by
  have p : 0 < R := by linarith
  unfold span
  positivity

lemma span_le (a : 4 ≤ R) : span R ≤ 1/(8*R) := by
  have p : 0 < R := by linarith
  unfold span
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

lemma span_small (a : 4 ≤ R) : span R ≤ 1/2 :=
  (span_le a).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))

lemma count_one (a : 4 ≤ R) (b : 0 ≤ D) : (1:ℝ) ≤ count R D := by
  refine le_trans ?_ (Nat.le_ceil (2*R*(D+1)))
  nlinarith

lemma delta_bounds (a : 4 ≤ R) (b : 0 ≤ D) :
    0 < delta R D ∧ delta R D ≤ span R := by
  have p := span_pos a
  have c := count_one a b
  have t := zero_lt_one.trans_le c
  exact ⟨div_pos p t,div_le_self p.le c⟩

lemma expense_nn (a : 4 ≤ R) (b : 0 ≤ D) : 0 ≤ expense R D := by
  obtain ⟨p,q⟩ := delta_bounds a b
  have h := log_nonneg ((le_div_iff₀ p).mpr (by linarith [span_small a] : 1*delta R D ≤ 2))
  unfold expense
  positivity

theorem payment (a : 4 ≤ R) (b : 0 ≤ D) :
    exp (-expense R D)*(2/delta R D)^(count R D) = exp (-D)*delta R D/2 := by
  have v := (delta_bounds a b).1
  have t : 0 < 2/delta R D := by positivity
  conv_lhs =>
    rhs
    arg 1
    rw [← exp_log t]
  rw [← exp_nat_mul,← exp_add,show -expense R D + (count R D:ℝ)*log (2/delta R D)
    = -D-log (2/delta R D) by unfold expense; ring,exp_sub,exp_log t]
  field_simp

lemma remainder (a : 4 ≤ R) :
    (slope R*(1+4*span R))^(count R D) ≤ exp (-D)/2 := by
  have p : 0 < R := by linarith
  have t := (slope_bounds (by linarith : 1 < R)).1
  have g := span_pos a
  have v : slope R*(1+4*span R) ≤ exp (-(1/(2*R))) := by
    have m := span_le a
    have w : 4*span R ≤ 1/(2*R) := by
      rw [show 1/(2*R) = 4*(1/(8*R)) by ring]
      linarith
    refine le_trans ?_ (add_one_le_exp _)
    have h := (slope_bounds (by linarith : 1 < R)).2
    have k : slope R = 1-2*(1/(2*R)) := by unfold slope; ring
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) v _).trans ?_
  rw [← exp_nat_mul]
  have j : (count R D:ℝ)*-(1/(2*R)) ≤ -D-1 := by
    rw [mul_neg,neg_le_sub_iff_le_add] 
    have e := Nat.le_ceil (2*R*(D+1))
    have q : D+1 ≤ (count R D:ℝ)*(1/(2*R)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      unfold count
      linarith
    linarith
  refine (exp_le_exp.mpr j).trans ?_
  rw [exp_sub]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (by linarith [add_one_le_exp 1])

#print axioms expense_nn
#print axioms payment
#print axioms remainder
end Arc
end YMCS.Marked.FiniteLevel.ThinDisk
