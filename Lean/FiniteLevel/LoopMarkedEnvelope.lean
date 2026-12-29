import LoopMarkedSites

/-!
# One Gaussian exponential moment covers the full finite order truncation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

def duty (n : ℕ) := (4194304:ℝ)*n^3

def siteScale (n : ℕ) := (16:ℝ)*n^2

def budget (n : ℕ) := duty n * (siteScale n)^3

def parcel (n : ℕ) := (4194304:ℝ)*n^2

variable {n k j : ℕ} {u : ℝ}

lemma duty_one (h : 0 < n) : 1 ≤ duty n := by
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast h))

lemma parcel_one (h : 0 < n) : 1 ≤ parcel n := by
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast h))

lemma budget_pos (h : 0 < n) : 0 < budget n := by
  unfold budget siteScale duty
  positivity

lemma envelope (h : 0 < n) (g : 1 ≤ u) (a : 1 ≤ j) (b : j ≤ n) :
    u^(3*j) / (budget n)^j ≤ Real.exp (u^2/(4*n)) / duty n := by
  have p : 0 < siteScale n := by unfold siteScale; positivity
  have d := zero_lt_one.trans_le (duty_one h)
  have t := zero_lt_one.trans_le g
  rw [budget,mul_pow,← pow_mul,mul_comm ((duty n)^j),← div_div,← div_pow]
  apply div_le_div₀ (Real.exp_pos _).le _ d (by simpa using pow_le_pow_right₀ (duty_one h) a)
  have c : 0 < (n:ℝ) := by positivity
  have y : u / siteScale n ≤ Real.exp (u / siteScale n) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ (by positivity) y _).trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  unfold siteScale
  have e : (j:ℝ) ≤ (n:ℝ) := by exact_mod_cast b
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left g c.le]

lemma parcel_eq (h : 0 < n) (t : ℝ) :
    (n:ℝ) * (t/duty n) = t/parcel n := by
  unfold duty parcel
  field_simp

lemma raised (h : 0 < n) (j : 1 ≤ k) (d : k ≤ n) (u : ℝ) :
    (Real.exp (u^2/(4*n)) / parcel n)^k ≤ Real.exp (u^2/4) / parcel n := by
  have r := zero_lt_one.trans_le (parcel_one h)
  rw [div_pow,← Real.exp_nat_mul]
  apply div_le_div₀ (Real.exp_pos _).le _ r (by simpa using pow_le_pow_right₀ (parcel_one h) j)
  apply Real.exp_le_exp.mpr
  have p : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast d
  field_simp
  exact (mul_le_mul_of_nonneg_right p (sq_nonneg u)).trans_eq (mul_comm _ _)

#print axioms budget_pos
#print axioms envelope
#print axioms parcel_eq
#print axioms raised
end YMCS.Torus.WilsonLoop.Marked.High
