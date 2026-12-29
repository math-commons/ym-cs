import CloverShellSmoothAlgebra
/-! Bounds on derivatives of all coefficients in the exact expansion about the true finite-volume mean. -/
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
variable {w l h : ℕ} {ρ X Y : ℝ}
variable {U V : ℕ → ℂ} {α K : ℝ}

lemma product_window (a : 0 ≤ α) {f : Fin n → ℕ → ℂ}
    (v : ∀ j, Window d s h α C (f j)) :
    Window d s h α ((2^h*C)^n) (fun t => ∏ j, f j t) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.prod_empty,pow_zero]
    exact Window.constant a (by simp)
  | succ n ih =>
    simp only [Fin.prod_univ_succ,pow_succ']
    exact Window.times a (v 0) (ih (fun j => v j.succ))

lemma coeff_window (a : 0 ≤ α) {c : ℕ → Fin n → ℂ} (p : 1 ≤ C)
    (v : ∀ j, Window d s h α C (fun t => c t j)) (w : Fin n → Choices β) :
    Window d s h α ((2^h*C)^n) (fun t => coeff (c t) w) := by
  refine product_window (f:=fun j t => weightAt (c t j) (w j)) a ?_
  intro j
  rcases w j with (b|b)|b
  · exact Window.constant (c:=(1:ℂ)) a (by simpa only [norm_one] using p)
  · exact Window.constant (c:=(-1:ℂ)) a (by simpa only [norm_neg,norm_one] using p)
  exact (v j).minus

lemma total_levels (β : ℝ) (n : ℕ) :
    ∑ a : Fin n → Choices β, Real.exp (-levelsOf a/32) ≤ (allowance+1)^n := by
  refine (sum_le_sum ?_).trans (total_fee β (fun _ : Fin n => 1) (C:=1) (by simp))
  intro a _
  rw [price_identity]
  have e : ‖coeff (fun _ : Fin n => 1) a‖ = 1 := by
    rw [coeff,norm_prod]
    apply prod_eq_one
    intro j _
    rcases a j with (z|z)|z <;> simp [weightAt]
  rw [e,one_mul]
  exact Real.exp_le_exp.mpr (by linarith [levels_nn a])
end Unpaired

end YMCS.Marked.Shell
end
