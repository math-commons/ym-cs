import LoopMarkedEnvelope

/-!
# Rescaled Taylor variables for an individual occurrence multiset
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

open YMCS.Curvature.Jet
variable {α ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

variable (n : ℕ) (d : α → ℝ) (hd : ∀ a, 0 < d a) (bd : ∀ a, ‖V.coeff a‖ ≤ d a)
    (hn : 0 < n)

def prices (a : α) := ((budget n * P.t)^V.p a * d a)⁻¹

include hn hd in
lemma prices_pos (a : α) : 0 < prices V P n d a := by
  have t := P.tp
  have h := budget_pos hn
  have u := hd a
  unfold prices
  positivity

lemma terms_capped (X : ι → E) {a : α} (ha : a ∈ m.support) {u : ℝ} (b : 1 ≤ u)
    (g : ∀ i ∈ used V m, Input.Q P (X i) ≤ u) :
    ‖V.term P X a‖ ≤ (P.t^V.p a * ‖V.coeff a‖) * u^(3*V.p a) := by
  refine (V.term_bound P a X).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (pow_nonneg P.tp.le _) (norm_nonneg _)))
  apply le_trans _ (pow_le_pow_right₀ b (slot_count V a))
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod (s:=univ) (f:=fun j => Input.Q P (X (V.loc a j))) (g:=fun _ => u)
      (fun _ _ => zero_le_one.trans (le_max_left _ _)) (fun i _ => g _ (used_slot V m ha i))

include hn hd bd
lemma one_letter (h : highOrder V m = n) (X : ι → E) {a : α} (ha : a ∈ m.support)
    {u : ℝ} (b : 1 ≤ u) (g : ∀ i ∈ used V m, Input.Q P (X i) ≤ u) :
    prices V P n d a * ‖V.term P X a‖ ≤ Real.exp (u^2/(4*n)) / duty n := by
  have p := P.tp
  have q := budget_pos hn
  have y := zero_lt_one.trans_le b
  have z := hd a
  refine le_trans ?_ (envelope hn b (V.pos a) ((price_le V m ha).trans_eq h))
  refine (mul_le_mul_of_nonneg_left (terms_capped V P m X ha b g)
    (prices_pos V P n d hd hn a).le).trans ?_
  rw [prices,mul_pow]
  field_simp
  exact bd a

variable [LinearOrder ι] [Fintype ι] (row : Row V P)
include row
lemma sum_letters (h : highOrder V m = n) (B : Finset ι) (X : ι → E)
    {u : ℝ} (b : 1 ≤ u) (g : ∀ i ∈ used V m, Input.Q P (X i) ≤ u) :
    bucket m (prices V P n d) (raw V P B X) ≤ Real.exp (u^2/(4*n)) / parcel n := by
  refine (raw_cost V P m _ (fun i => (prices_pos V P n d hd hn i).le) row B X).trans ?_
  refine (sum_le_sum (s:=m.support) (fun i hi =>
    one_letter V P m n d hd bd hn h X hi b g)).trans ?_
  rw [sum_const,nsmul_eq_mul,← parcel_eq hn]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ((count_le V m).trans_eq h))
    (div_nonneg (Real.exp_pos _).le (zero_le_one.trans (duty_one hn)))

#print axioms prices_pos
#print axioms terms_capped
#print axioms one_letter
#print axioms sum_letters
end YMCS.Torus.WilsonLoop.Marked.High
