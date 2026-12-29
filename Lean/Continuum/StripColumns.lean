import StripCubes
/-! Column-square bounds imply convergence of the two-strip sum. Spend at most half of the thermal time on the fixed width and separation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {P : MatrixEntries} {h μ : ℝ}

def Bounded (P : MatrixEntries) (C : ℝ) := Columns P ∧
  ∀ i, (∑' j, ‖P (j,i)‖^2) ≤ C

lemma delay (u : HeatList f X) (p : 0 < t) (m : 0 < μ) (a : s ≤ t/2) (i : ℕ) :
    prob X t i * exp (s * shifted X μ i) ≤ thermal X (t/2) i := by
  rcases (u.1 i).eq_or_lt with e|e
  · simp [prob,thermal,← e,Real.zero_rpow p.ne',Real.zero_rpow (half_pos p).ne']
  rw [prob_shift u e μ]
  refine (mul_le_mul_of_nonneg_right (div_le_self (exp_pos _).le
    (mass_one (thermal_list u p))) (exp_pos _).le).trans ?_
  rw [← exp_add,show thermal X (t/2) i = exp (-(t/2)*shifted X μ i) by
    rw [shifted,if_pos e,mul_sub,exp_sub,heat_term e,heat_term u.top]; rfl]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right a (energy_nn u m i)])

lemma Bounded.column (b : Bounded P C) {E : ℕ → ℝ} (e : ∀ i, 0 ≤ E i) (a : 0 ≤ s) (i : ℕ) :
    Summable (fun j => exp (-s*E j) * ‖P (j,i)‖^2) ∧
      0 ≤ Strip.column P E s i ∧ Strip.column P E s i ≤ C := by
  have v (j : ℕ) : exp (-s*E j) * ‖P (j,i)‖^2 ≤ ‖P (j,i)‖^2 :=
    mul_le_of_le_one_left (sq_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a) (e j)))
  have q := Summable.of_nonneg_of_le (fun _ => by positivity) v (b.1 i)
  exact ⟨q,tsum_nonneg (fun _ => by positivity),(q.tsum_le_tsum v (b.1 i)).trans (b.2 i)⟩

lemma Bounded.row (b : Bounded P C) (u : HeatList f X) (p : 0 < t)
    (m : 0 < μ) (a : 0 ≤ s) (w : 2*h+s ≤ t/2) (i : ℕ) :
    Strip.row (entry P X μ h t) (shifted X μ) s i ≤ thermal X (t/2) i * C := by
  have v := (b.column (energy_nn u m) a i).2
  rw [entry,row_eq]
  exact mul_le_mul (delay u p m w i) v.2 v.1 ((thermal_list u (half_pos p)).nn i)

theorem Bounded.summable (b : Bounded P C) (u : HeatList f X) (p : 0 < t)
    (m : 0 < μ) (a : 0 ≤ s) (w : 2*h+s ≤ t/2) : Summable (pairTerms P X μ h t s) := by
  have e (i : ℕ × ℕ) : 0 ≤ pairTerms P X μ h t s i :=
    mul_nonneg (amp_nn (prob_nn u p) _) (exp_pos _).le
  rw [summable_prod_of_nonneg e]
  refine ⟨fun i => ?_,Summable.of_nonneg_of_le
    (fun i => tsum_nonneg fun j => e (i,j)) (b.row u p m a w)
    ((thermal_list u (half_pos p)).sum.mul_right C)⟩
  simp only [pairTerms,entry,term_eq]
  exact (b.column (energy_nn u m) a i).1.mul_left _

end Strip

end Exterior
end YMCS.Five
end
