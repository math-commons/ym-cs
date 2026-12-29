import QuotientComplex
import ProjectSeries

set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PeriodicCoefficient
noncomputable section
open AbsoluteComposition AbsoluteSeries Occurrence Evaluation
variable {α : Type} [Fintype α] {r B : ℝ}

lemma phase_limit {n m : ℕ} (e : n < m) :
    ∃ t : Circle, (t:ℂ)^n ≠ (t:ℂ)^m := by
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_lt e
  have a : m = n + (d+1) := by omega
  let t := Circle.exp (Real.pi / ((d:ℝ)+1))
  have b : (t:ℂ)^(d+1) = -1 := by
    rw [show (t:ℂ) = _ from Circle.coe_exp _,← Complex.exp_nat_mul,
      Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,
      Nat.cast_add,Nat.cast_one,Complex.ofReal_natCast,← mul_assoc,
      mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero d),Complex.exp_pi_mul_I]
  refine ⟨t,?_⟩
  rw [a,pow_add,b,mul_neg_one]
  intro u
  have h0 : (2:ℂ) * (t:ℂ)^n = 0 := by linear_combination u
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ (by simp))) h0

def phase (m : α →₀ ℕ) (g : α → Circle) := ∏ j, (g j:ℂ)^m j

lemma unit_phase (m : α →₀ ℕ) (g : α → Circle) : ‖phase m g‖ = 1 := by
  simp [phase,norm_prod,norm_pow]

lemma phase_ne (m : α →₀ ℕ) (g : α → Circle) : phase m g ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [unit_phase]; norm_num)

lemma phase_mul (m : α →₀ ℕ) (g h : α → Circle) :
    phase m (g*h) = phase m g * phase m h := by
  simp [phase,mul_pow,prod_mul_distrib]

lemma phase_cont (m : α →₀ ℕ) : Continuous (phase m) :=
  continuous_finsetProd _ fun i _ => ((continuous_subtype_val.comp (continuous_apply i)).pow _)

def onePhase (i : α) (a : Circle) (j : α) := if i = j then a else 1

lemma phase_at (m : α →₀ ℕ) (i : α) (a : Circle) :
    phase m (onePhase i a) = (a:ℂ)^(m i) := by
  rw [phase,prod_eq_single i]
  · simp [onePhase]
  · intro j _ h
    simp [onePhase,Ne.symm h]
  · simp

lemma separate {m n : α →₀ ℕ} (h : m ≠ n) :
    ∃ g : α → Circle, phase m g ≠ phase n g := by
  obtain ⟨i,b⟩ : ∃ i, m i ≠ n i := by
    by_contra! e
    exact h (Finsupp.ext e)
  rcases lt_or_gt_of_ne b with c|c
  · obtain ⟨a,d⟩ := phase_limit c
    exact ⟨onePhase i a,by rw [phase_at,phase_at]; exact d⟩
  obtain ⟨a,d⟩ := phase_limit c
  exact ⟨onePhase i a,by rw [phase_at,phase_at]; exact Ne.symm d⟩

end
end YMCS.PeriodicCoefficient
