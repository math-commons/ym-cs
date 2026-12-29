import CloverShellOpGeometric
/-! A geometric packing condition on a set of sites gives an exponential bound on every joint band of the actual signed clovers. -/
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

def Pack (i : ℕ) (x : Fin n → Site N) :=
  ∀ (P : Probe → ℕ → ℝ → Prop) (u : Fin n → Probe) (t : Fin n → ℝ), (∀ j, (∀ d, block 7 d (u j)) ∧ P (u j) 1 (t j)) →
    ∃ f, laid 7 i N P f n (∑ j, t j) ∧
      ∀ U : Field N, sample N f U = ∏ j, placed (x j) (u j) U

def levelsOf (a : Fin n → Choices β) := ∑ j, heightAt (a j)

theorem joint_band (g : 0 < β) (q : GridRate β k i N B) (h : 0 < i) (w : 0 < n)
    (p : Fin n → Label) {x : Fin n → Site N} (e : Pack i x) (a : Fin n → Choices β) :
    ‖expectation β k (strand p x a)‖ ≤ Real.exp (n*B - levelsOf a / 32) := by
  obtain ⟨f,v,b⟩ := e (active β i) (fun j => pick β (p j) (a j)) (fun j => heightAt (a j))
    (fun j => good_pick g _ h _)
  have d : strand p x a = sample N f := funext fun U => (b U).symm
  rw [d]
  exact q _ _ _ w v

lemma total_fee (β : ℝ) (c : Fin n → ℂ) (h : ∀ j, ‖c j‖ ≤ C) :
    ∑ a : Fin n → Choices β, ∏ j, fee (c j) (a j) ≤ (allowance+C)^n := by
  rw [← Fintype.prod_sum (fun j (d : Choices β) => fee (c j) d)]
  refine (prod_le_prod (g:=fun _ => allowance+C)
    (fun j _ => sum_nonneg fun _ _ => fee_nn _ _)
    (fun j _ => (fee_bound β (c j)).trans (by gcongr; exact h j))).trans_eq ?_
  simp

lemma price_identity (c : Fin n → ℂ) (a : Fin n → Choices β) :
    ∏ j, fee (c j) (a j) = ‖coeff c a‖ * Real.exp (-levelsOf a/64) := by
  simp only [fee,coeff,prod_mul_distrib,norm_prod,← Real.exp_sum,levelsOf,← sum_div,sum_neg_distrib]

end Unpaired

end YMCS.Marked.Shell
end
