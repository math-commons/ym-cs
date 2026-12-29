import CloverShellOpCost
/-! Truncate by the sum of all levels while holding the signed means fixed. The estimate covers words of arbitrary degree. -/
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

def lowWord (β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (c : Fin n → ℂ) (t : ℝ) :=
  ∑ a ∈ (univ : Finset (Fin n → Choices β)).filter (fun a => levelsOf a < t), bandTerm k p x c a

def fullPrice (B C : ℝ) (n : ℕ) := (allowance+C)^n * Real.exp (n*B)

lemma fullPrice_pos (B : ℝ) (c : 0 ≤ C) (n : ℕ) : 0 < fullPrice B C n := by
  have := allowance_pos
  unfold fullPrice
  positivity

theorem word_cost (g : 0 < β) (q : GridRate β k i N B) (h : 0 < i) (w : 0 < n)
    (p : Fin n → Label) (e : Pack i x) (c : Fin n → ℂ) (b : ∀ j, ‖c j‖ ≤ C) (a : Wide N) :
    ‖expectation β k (shifted β p x c)‖ ≤ fullPrice B C n := by
  rw [develop a g.le]
  simpa only [zero_div,sub_zero,bandTerm,fullPrice] using
    sum_price g q h w p e c b univ (t:=0) (fun _ _ => levels_nn _)

theorem word_error (g : 0 < β) (q : GridRate β k i N B) (h : 0 < i) (w : 0 < n)
    (p : Fin n → Label) (e : Pack i x) (c : Fin n → ℂ) (b : ∀ j, ‖c j‖ ≤ C)
    (a : Wide N) (t : ℝ) :
    ‖expectation β k (shifted β p x c) - lowWord β k p x c t‖ ≤
      fullPrice B C n * Real.exp (-t/64) := by
  rw [develop a g.le,lowWord]
  have u := sum_filter_add_sum_filter_not (s:=univ) (fun z : Fin n → Choices β => levelsOf z < t)
    (bandTerm k p x c)
  change ‖(∑ z : Fin n → Choices β, bandTerm k p x c z) - _‖ ≤ _
  rw [← u,add_sub_cancel_left,fullPrice,mul_assoc,← Real.exp_add,neg_div,← sub_eq_add_neg]
  exact sum_price g q h w p e c b _ fun z y => le_of_not_gt (mem_filter.mp y).2

end Unpaired

end YMCS.Marked.Shell
end
