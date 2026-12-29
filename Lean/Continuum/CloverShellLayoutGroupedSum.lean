import CloverShellLayoutGroupedPrice
/-! Geometric summation of all finite band terms before the physical scaling. -/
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

lemma group_total (w : 0 < n) (β : ℝ) (c : Fin n → ℂ) (b : ∀ j, ‖c j‖ ≤ C) :
    ∑ a : Fin n → Choices β, ∏ j, groupFee n (c j) (a j) ≤ (groupBudget n+C)^n := by
  rw [← Fintype.prod_sum (fun j (d : Choices β) => groupFee n (c j) d)]
  refine (prod_le_prod (g:=fun _ => groupBudget n+C)
    (fun j _ => sum_nonneg fun _ _ => groupNN _ _)
    (fun j _ => (groupBound w β (c j)).trans (by gcongr; exact b j))).trans_eq ?_
  simp

lemma group_identity (c : Fin n → ℂ) (a : Fin n → Choices β) :
    ∏ j, groupFee n (c j) (a j) = ‖coeff c a‖ * Real.exp (-levelsOf a/n/32) := by
  simp only [groupFee,coeff,prod_mul_distrib,norm_prod,← Real.exp_sum,levelsOf,← sum_div,sum_neg_distrib]

theorem group_average (g : 0 < β) (q : GroupRate β k n i N B) (h : 0 < i) (w : 0 < n)
    (p : Fin n → Label) (x : Fin n → Site N) (e : ∀ d, (n+1)*reserve n i ≤ (N d).val)
    (c : Fin n → ℂ) (b : ∀ j, ‖c j‖ ≤ C) (u : Wide N) :
    ‖expectation β k (shifted β p x c)‖ ≤ (groupBudget n+C)^n * Real.exp (n*B) := by
  rw [develop u g.le]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (group_total w β c b) (Real.exp_pos _).le))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [norm_mul,group_identity,mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ((group_band g q h w p e a).trans_eq ?_) (norm_nonneg _)
  congr 1
  ring

end Unpaired

end YMCS.Marked.Shell
end
