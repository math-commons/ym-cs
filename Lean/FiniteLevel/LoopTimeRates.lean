import LoopTimePartial
/-!
# Signed plaquette masks with geometric errors and linearly growing radii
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

open Real Vacuum.Forest LocalDet Near Layer Mirror

variable {δ c t D R S : ℝ} {q : Weight N}

lemma Controlled.mono (h : Controlled β k R q) (e : R ≤ S) : Controlled β k S q :=
  fun L => (h L).trans e

lemma funded_marks (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D) (u : Funded N β k D c)
    (s : 0 < r) (v : c + t ≤ β/2*r) : Marks N β k r (exp (-t)) := by
  intro S L
  have h := charged_flag d p b u v (ramp_bad s) L (unitSources N) S
  rw [← exp_nat_mul,mul_neg,mul_comm _ t]
  simpa [unitSources,Sources.eval,mean,data,heavy] using! h

lemma price {n : ℕ} (d : 0 ≤ δ) (h : n*δ ≤ 1) :
    (1+δ)^n - 1 ≤ 2 * (n*δ) := by
  have a : 0 ≤ (n:ℝ) * δ := by positivity
  have b := Real.abs_exp_sub_one_le (show |(n:ℝ)*δ| ≤ 1 by rw [abs_of_nonneg a]; exact h)
  rw [abs_of_nonneg a] at b
  refine le_trans ?_ ((le_abs_self _).trans b)
  rw [exp_nat_mul]
  exact sub_le_sub (pow_le_pow_left₀ (by positivity)
    (le_trans (add_comm 1 δ).le (add_one_le_exp δ)) n) le_rfl

def rate (m : ℕ) := (1/2:ℝ)^m
def tax (L m : ℕ) := log ((L:ℝ)+1) + ((m:ℝ)+1)
def base (c : ℝ) (L : ℕ) := c + log ((L:ℝ)+1) + 1
def radius (β c : ℝ) (L m : ℕ) := 2 * (base c L + m) / β

lemma rate_pos (m : ℕ) : 0 < rate m := by unfold rate; positivity

lemma base_one (h : 0 ≤ c) (L : ℕ) : 1 ≤ base c L :=
  le_add_of_nonneg_left (add_nonneg h (log_nonneg (by simp)))

lemma radius_pos (b : 0 < β) (h : 0 ≤ c) (L m : ℕ) : 0 < radius β c L m := by
  have p := zero_lt_one.trans_le (base_one h L)
  unfold radius
  positivity

lemma radius_mono (b : 0 < β) (c : ℝ) (L m : ℕ) : radius β c L m ≤ radius β c L (m+1) := by
  apply div_le_div_of_nonneg_right _ b.le
  push_cast
  linarith

lemma tax_limit {n L : ℕ} (h : n ≤ L) (m : ℕ) :
    (n:ℝ) * exp (-(tax L m)) ≤ rate (m+1) := by
  have p : 0 < (L:ℝ)+1 := by positivity
  have e : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  have u : (n:ℝ) / ((L:ℝ)+1) ≤ 1 :=
    (div_le_one p).mpr ((show (n:ℝ) ≤ L by exact_mod_cast h).trans (lt_add_one _).le)
  rw [tax,neg_add,exp_add,exp_neg (log _),exp_log p,← mul_assoc,← div_eq_mul_inv]
  refine (mul_le_of_le_one_left (exp_pos _).le u).trans ?_
  rw [show -((m:ℝ)+1) = (↑(m+1:ℕ):ℝ)*(-1) by push_cast; ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le e _

lemma charged (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D) (u : Funded N β k D c)
    {L : ℕ} {T : Finset (Place N)} (h : T.card ≤ L) (m : ℕ) :
    Controlled β k (rate m) (mask (radius β c L m) T - 1) := by
  have f : 0 < β := by linarith
  have v : c + tax L m ≤ β/2 * radius β c L m := by
    unfold tax radius base
    field_simp
    linarith
  have a := funded_marks d b p u (radius_pos f u.1 L m) v
  have e := tax_limit h m
  have w : rate (m+1) ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine (a.residue T).mono ((price (exp_pos _).le (e.trans w)).trans ?_)
  exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [rate,rate,pow_succ]; ring)

end Ribbon

#print axioms Ribbon.Controlled.mono
#print axioms Ribbon.funded_marks
#print axioms Ribbon.price
#print axioms Ribbon.rate_pos
#print axioms Ribbon.base_one
#print axioms Ribbon.radius_pos
#print axioms Ribbon.radius_mono
#print axioms Ribbon.tax_limit
#print axioms Ribbon.charged

end YMCS.Torus.WilsonLoop.Time
