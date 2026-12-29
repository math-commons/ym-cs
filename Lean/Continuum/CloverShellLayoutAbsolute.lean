import CloverShellLayoutStrand
/-! Exponential absolute summability after signed averaging of each centered band term, uniformly at every separated observation. -/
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

def SummableTerms (β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N) (c : Fin n → ℂ) (D : ℝ) :=
  ∑ a : Fin n → Choices β, ‖bandTerm k p x c a‖ * Real.exp (levelsOf a/64) ≤ D

theorem sum_decay (p : Fin n → Label) (c : Fin n → ℂ) (b : ∀ j, ‖c j‖ ≤ C)
    (u : ∀ a : Fin n → Choices β, ‖expectation β k (strand p x a)‖ ≤
      Real.exp (n*B-levelsOf a/32)) :
    SummableTerms β k p x c (fullPrice B C n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (total_fee β c b) (Real.exp_pos (n*B)).le)
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [bandTerm,norm_mul,price_identity,mul_assoc,mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (u a)
    (Real.exp_pos _).le).trans_eq ?_) (norm_nonneg _)
  rw [← Real.exp_add]
  congr 1
  ring

lemma SummableTerms.tail {p : Fin n → Label} {c : Fin n → ℂ}
    (q : SummableTerms β k p x c D) (A : Finset (Fin n → Choices β))
    (l : ∀ a ∈ A, t ≤ levelsOf a) :
    ‖∑ a ∈ A, bandTerm k p x c a‖ ≤ D * Real.exp (-t/64) := by
  refine (norm_sum_le _ _).trans ?_
  have z := mul_le_mul_of_nonneg_right q (Real.exp_pos (-t/64)).le
  rw [sum_mul] at z
  refine le_trans ?_ z
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun a _ _ => by positivity))
  refine sum_le_sum fun a h => ?_
  rw [mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by linarith [l a h]))

end Unpaired

end YMCS.Marked.Shell
end
