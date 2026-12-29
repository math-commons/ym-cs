import Masked

/-!
# Patch errors and direct stability of a log

Keep the change of the exponent as an independent collection of
labels. Removing all of them gives an exact projection of the rooted
log. Even if a removed label occurs repeatedly, only one normalization
factor is needed.
-/

namespace YMCS.RootError
open Finset Real Occurrence OccurrenceRange Masked RootSplit CountableRows Vertices
open MeasureTheory Activities
noncomputable section

variable {α : Type*} {v w : α → ℂ} {D : α → ℝ} {τ ε : ℝ}

structure Change (v w : α → ℂ) (D : α → ℝ) (τ ε : ℝ) : Prop where
  nn : 0 ≤ ε
  full : ∀ i, ‖v i‖ * exp (τ * D i) ≤ 1
  drop : ∀ i, v i ≠ w i → w i = 0 ∧ ‖v i‖ * exp (τ * D i) ≤ ε

theorem product (H : Change v w D τ ε) (m : α →₀ ℕ)
    (ne : power v m ≠ power w m) :
    ‖power v m - power w m‖ * exp (τ*length D m) ≤ ε := by
  classical
  obtain ⟨i,hi,h⟩ : ∃ i ∈ m.support, v i ≠ w i := by
    by_contra! bad
    apply ne
    unfold power Finsupp.prod
    exact prod_congr rfl (fun i hi => by simp only [bad i hi])
  have zm := Finsupp.mem_support_iff.mp hi
  have z : power w m = 0 := by
    unfold power Finsupp.prod
    apply prod_eq_zero hi
    simp only [(H.drop i h).1,zero_pow zm]
  rw [z,sub_zero,power,Finsupp.prod,norm_prod,length,mul_sum,exp_sum,
    ← prod_mul_distrib]
  let a (j : α) := (‖v j‖*exp (τ * D j)) ^ m j
  have eq (j : α) :
      ‖v j ^ m j‖ * exp (τ * ((m j : ℝ)*D j)) = a j := by
    rw [norm_pow,mul_left_comm,exp_nat_mul,← mul_pow]
  simp_rw [eq]
  rw [← mul_prod_erase _ a hi]
  have nn (j : α) : 0 ≤ ‖v j‖*exp (τ * D j) := by positivity
  have paid : a i ≤ ε :=
    (pow_le_of_le_one (nn i) (H.full i) zm).trans (H.drop i h).2
  exact (mul_le_of_le_one_right (pow_nonneg (nn _) _)
    (prod_le_one (fun j _ => pow_nonneg (nn j) _)
      (fun j _ => pow_le_one₀ (nn j) (H.full j)))).trans paid

theorem disk (H : Change v w D τ ε) (pos : 0 ≤ τ) (nn : ∀ i, 0 ≤ D i) :
    (∀ i, ‖v i‖ ≤ 1) ∧ (∀ i, ‖w i‖ ≤ 1) := by
  have h (i : α) := (le_mul_of_one_le_right (norm_nonneg (v i))
    (one_le_exp (mul_nonneg pos (nn i)))).trans (H.full i)
  refine ⟨h,fun i => ?_⟩
  by_cases e : v i = w i
  · rw [← e]; exact h i
  simp [(H.drop i e).1]

theorem reserve {σ ν d r : ℝ} (H : Change v w D (σ+ν) ε)
    (hs : 0 ≤ σ) (hn : 0 ≤ ν) (m : α →₀ ℕ)
    (ne : power v m ≠ power w m) (hd : d ≤ length D m) (hr : r ≤ length D m) :
    ‖power v m - power w m‖ * exp (σ*d) ≤ ε * exp (-(ν*r)) := by
  rw [← div_le_iff₀ (exp_pos _),mul_div_assoc,← exp_sub]
  refine le_trans ?_ (product H m ne)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hd hs,mul_le_mul_of_nonneg_left hr hn]

variable {ι E : Type*} [LinearOrder ι] [Fintype ι]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) (x : ι)
  {σ ν r : ℝ} (H : Change v w D (σ+ν) ε)

def piece (v : α → ℂ) (m : α →₀ ℕ) :=
  values V P μ v x m / (sites V.S m.support).card

omit [BorelSpace E] in
theorem piece_bound {d : (α →₀ ℕ) → ℝ}
    (hs : 0 ≤ σ) (hn : 0 ≤ ν) (h : Change v w D (σ+ν) ε)
    (measure : ∀ m, power v m ≠ power w m → coeff V P μ univ x m ≠ 0 →
      d m ≤ length D m ∧ r ≤ length D m) (m : α →₀ ℕ) :
    ‖piece V P μ x v m - piece V P μ x w m‖ * exp (σ*d m) ≤
      ε * exp (-(ν*r)) * ‖coeff V P μ univ x m‖ := by
  have he := h.nn
  unfold piece values
  by_cases zero : coeff V P μ univ x m = 0
  · simp [zero]
  by_cases e : power v m = power w m
  · rw [e,sub_self,norm_zero,zero_mul]; positivity
  obtain ⟨hd,hr⟩ := measure m e zero
  rw [← sub_div,← sub_mul,norm_div,Complex.norm_natCast,norm_mul]
  by_cases card : (sites V.S m.support).card = 0
  · rw [card,Nat.cast_zero,div_zero,zero_mul]; positivity
  have k : (1:ℝ) ≤ (sites V.S m.support).card :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.mpr card
  refine (mul_le_mul_of_nonneg_right (div_le_self (by positivity) k) (exp_pos _).le).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (reserve h hs hn m e hd hr) (norm_nonneg _)

variable [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)

include dim row slack H

theorem estimate {d : (α →₀ ℕ) → ℝ}
    (hs : 0 ≤ σ) (hn : 0 ≤ ν) (nn : ∀ i, 0 ≤ D i) (nd : ∀ m, 0 ≤ d m)
    (measure : ∀ m, power v m ≠ power w m → coeff V P μ univ x m ≠ 0 →
      d m ≤ length D m ∧ r ≤ length D m) :
    let cost := fun m => ‖piece V P μ x v m - piece V P μ x w m‖ * exp (σ*d m)
    Summable cost ∧ (∑' m, cost m) ≤ ε * exp (-(ν*r))*(P.t/P.u)^2 ∧
      ‖part (parts V P μ v) x - part (parts V P μ w) x‖ ≤
        ε * exp (-(ν*r))*(P.t/P.u)^2 := by
  intro cost
  obtain ⟨s,b,_⟩ := coefficients V P μ dim row slack (mem_univ x)
  have bound := piece_bound V P μ x hs hn H measure
  have big := s.mul_left (ε * exp (-(ν*r)))
  have a : Summable cost := Summable.of_nonneg_of_le (fun m =>
    mul_nonneg (norm_nonneg _) (exp_pos _).le) bound big
  have small := a.tsum_le_tsum bound big
  rw [tsum_mul_left] at small
  have upper := small.trans (mul_le_mul_of_nonneg_left b (mul_nonneg H.nn (exp_pos _).le))
  refine ⟨a,upper,le_trans ?_ upper⟩
  obtain ⟨hv,hw⟩ := disk H (add_nonneg hs hn) nn
  have h := (formula V P μ dim row slack v hv x).sub (formula V P μ dim row slack w hw x)
  exact h.norm_le_of_bounded a.hasSum fun m => le_mul_of_one_le_right (norm_nonneg _)
    (one_le_exp (mul_nonneg hs (nd m)))

end
end YMCS.RootError
