import CloverShellOpCover
/-! Absolute summation over all joint band labels leaves an exponential tail in their total level. -/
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

variable {x : Fin n → Site N}

def bandTerm (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N) (c : Fin n → ℂ)
    (a : Fin n → Choices β) := coeff c a * expectation β k (strand p x a)

lemma term_price (g : 0 < β) (q : GridRate β k i N B) (h : 0 < i) (w : 0 < n)
    (p : Fin n → Label) (e : Pack i x) (c : Fin n → ℂ) (a : Fin n → Choices β)
    (u : t ≤ levelsOf a) :
    ‖bandTerm k p x c a‖ ≤ (∏ j, fee (c j) (a j)) * Real.exp (n*B - t/64) := by
  rw [bandTerm,norm_mul,price_identity,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((joint_band g q h w p e a).trans
    (Real.exp_le_exp.mpr (by linarith only [u]))) (norm_nonneg _)

lemma sum_price (g : 0 < β) (q : GridRate β k i N B) (h : 0 < i) (w : 0 < n)
    (p : Fin n → Label) (e : Pack i x) (c : Fin n → ℂ) (b : ∀ j, ‖c j‖ ≤ C)
    (A : Finset (Fin n → Choices β)) (l : ∀ a ∈ A, t ≤ levelsOf a) :
    ‖∑ a ∈ A, bandTerm k p x c a‖ ≤ (allowance+C)^n * Real.exp (n*B-t/64) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a ha =>
    term_price g q h w p e c a (l a ha)).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun a _ _ => prod_nonneg fun j _ => fee_nn (c j) (a j))).trans (total_fee β c b)) (Real.exp_pos _).le

lemma levels_nn (a : Fin n → Choices β) : 0 ≤ levelsOf a := by
  refine sum_nonneg fun j _ => ?_
  rcases a j with (d|d)|d <;> simp [heightAt]

end Unpaired

end YMCS.Marked.Shell
end
