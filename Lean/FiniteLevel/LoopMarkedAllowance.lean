import LoopMarkedFront

/-!
# Charging the frontier by the remaining proportion of high degree
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {ι : Type} (P : Parameters) (N : ℕ) (F : Finset ι)

def allowance (n : ℕ) := Real.exp (F.card * (n:ℝ) / N) * ((N:ℝ)*P.C)^n

variable (hN : 0 < N)
include hN
lemma base_one : 1 ≤ (N:ℝ)*P.C :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) P.hc

lemma after_one [DecidableEq ι] (S : Finset ι) {k j : ℕ} (a : j ≤ k) (b : k < N) :
    allowance P N (F ∪ S) j ≤ allowance P N F k * Real.exp (8*S.card) := by
  have p : 0 < (N:ℝ) := by positivity
  have w : ((F ∪ S).card:ℝ) ≤ F.card + (S.card:ℝ) := by exact_mod_cast card_union_le F S
  have u : (j:ℝ) ≤ k := by exact_mod_cast a
  have v : (k:ℝ) < N := by exact_mod_cast b
  have d : ((F ∪ S).card:ℝ)*j/N ≤ (F.card:ℝ)*k/N + 8*S.card := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul w u (by positivity)
      (by positivity)) p.le) ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg S.card : (0:ℝ) ≤ _)]
  rw [allowance,allowance,mul_right_comm,← Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr d) (pow_le_pow_right₀ (base_one P N hN) a)
    (pow_nonneg (zero_le_one.trans (base_one P N hN)) _) (Real.exp_pos _).le

lemma advance (k : ℕ) :
    allowance P N F k * (F.card * P.C) ≤ allowance P N F (k+1) := by
  have p : 0 < (N:ℝ) := by positivity
  have q := zero_lt_one.trans_le P.hc
  have y := Real.add_one_le_exp ((F.card:ℝ)/N)
  have h : (F.card:ℝ) ≤ Real.exp (F.card / (N:ℝ)) * N :=
    (div_le_iff₀ p).mp (le_trans (le_add_of_nonneg_right zero_le_one) y)
  calc
    _ ≤ allowance P N F k * (Real.exp (F.card / (N:ℝ)) * N * P.C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h q.le)
        (by unfold allowance; positivity)
    _ = _ := by
      rw [allowance,allowance,Nat.cast_add,Nat.cast_one,pow_succ,mul_add,add_div,mul_one,
        Real.exp_add]
      ring

#print axioms base_one
#print axioms after_one
#print axioms advance
end YMCS.Torus.WilsonLoop.Marked.High
