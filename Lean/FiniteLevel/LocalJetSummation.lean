import LocalJetWeighted
/-!
# Summing high powers with a fixed polynomial loss per degree
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

def price (A t : ℝ) (K D n : ℕ) := (A * t * n^K)^D * (2:ℝ)⁻¹ ^ n

def reserve (A : ℝ) (K D : ℕ) :=
  A^D * ∑' n : ℕ, (n:ℝ)^(K*D) * (2:ℝ)⁻¹ ^ n

lemma price_eq (A t : ℝ) (K D n : ℕ) :
    price A t K D n =
    (A^D * t^D) * ((n:ℝ)^(K*D) * (2:ℝ)⁻¹ ^ n) := by
  rw [price,mul_pow,mul_pow,← pow_mul]
  ring

theorem affordable (A t : ℝ) (K D : ℕ) :
    Summable (price A t K D) ∧ ∑' n, price A t K D n = reserve A K D * t^D := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (K*D)
      (by norm_num : ‖(2:ℝ)⁻¹‖ < 1)
  constructor
  · simpa only [funext (price_eq A t K D)] using h.mul_left (A^D*t^D)
  · simp_rw [price_eq,tsum_mul_left,reserve]
    ring

lemma degree_bound {D n : ℕ} {x a : ℝ} (p : 0 ≤ x)
    (w : a ≤ 1) (u : D ≤ n → a ≤ x^n) :
    (if D ≤ n then a else 0) ≤ x^D := by
  split
  · rename_i h
    rcases le_total x 1 with e|e
    · exact (u h).trans (pow_le_pow_of_le_one p e h)
    exact w.trans (one_le_pow₀ e)
  exact pow_nonneg p _

theorem sum_higher {A t : ℝ} {K D : ℕ} {a : ℕ → ℝ}
    (h : 0 ≤ A) (p : 0 ≤ t) (b : ∀ n, 0 ≤ a n)
    (w : ∀ n, a n ≤ 1) (u : ∀ n, D ≤ n → a n ≤ (A * t * (n:ℝ)^K)^n) :
    let f := fun n => (if D ≤ n then a n else 0) * (2:ℝ)⁻¹ ^ n
    Summable f ∧ ∑' n, f n ≤ reserve A K D * t^D := by
  intro f
  have g : ∀ n, 0 ≤ f n := by
    intro n
    unfold f
    split
    · exact mul_nonneg (b n) (by positivity)
    simp
  have j : ∀ n, f n ≤ price A t K D n :=
    fun n => mul_le_mul_of_nonneg_right (degree_bound (by positivity) (w n) (u n)) (by positivity)
  obtain ⟨s,e⟩ := affordable A t K D
  have m := Summable.of_nonneg_of_le g j s
  exact ⟨m,(m.tsum_le_tsum j s).trans_eq e⟩

#print axioms price_eq
#print axioms affordable
#print axioms degree_bound
#print axioms sum_higher

end YMCS.Curvature.Jet
