import CloverShellOpDevelop
/-! Keep half the decay for discarding high total levels. The remaining absolute sum per clover is bounded independently of the cutoff. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def allowance := 2 / (1 - Real.exp (-1/64))

lemma allowance_pos : 0 < allowance :=
  div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))

lemma finite_budget (m : ℕ) :
    ∑ j : Fin m, 2 * Real.exp (-(j.val:ℝ)/64) ≤ allowance := by
  let q := Real.exp (-1/64)
  have a : 0 < q := Real.exp_pos _
  have b : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have e (j : ℕ) : 2 * Real.exp (-(j:ℝ)/64) = allowance*q^j-allowance*q^(j+1) := by
    have l : Real.exp (-(j:ℝ)/64) = q^j := by
      unfold q
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [l,pow_succ,← mul_assoc]
    change 2*q^j = 2/(1-q)*q^j - 2/(1-q)*q^j*q
    have := sub_pos.mpr b
    field_simp
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 2 * Real.exp (-(j:ℝ)/64))]
  simp only [e]
  rw [sum_range_sub' (fun j => allowance*q^j),pow_zero,mul_one]
  exact sub_le_self _ (mul_nonneg allowance_pos.le (pow_nonneg a.le _))

def fee (c : ℂ) (j : Choices β) := ‖weightAt c j‖ * Real.exp (-heightAt j / 64)

lemma fee_nn (c : ℂ) (j : Choices β) : 0 ≤ fee c j :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

lemma fee_bound (β : ℝ) (c : ℂ) :
    ∑ j : Choices β, fee c j ≤ allowance + ‖c‖ := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_unique,fee,weightAt,heightAt,norm_neg,norm_one,one_mul,neg_zero,zero_div,Real.exp_zero,mul_one]
  have h := finite_budget ⌈β⌉₊
  simp only [two_mul,sum_add_distrib] at h
  exact add_le_add_left h _

end Unpaired

end YMCS.Marked.Shell
end
