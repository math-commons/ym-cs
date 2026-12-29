import CloverShellCoarseOccupiedWindow
import CloverShellLayoutGroupedSum
import CloverShellSmoothSum
/-! High differences commute with the complete band sum on each grouped time strip. -/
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

lemma plate_levels (β : ℝ) (w : 0 < n) :
    ∑ a : Fin n → Choices β, Real.exp (-levelsOf a/n/32) ≤ (groupBudget n+1)^n := by
  refine (sum_le_sum ?_).trans (group_total w β (fun _ : Fin n => 1) (C:=1) (by simp))
  intro a _
  rw [group_identity]
  have e : ‖coeff (fun _ : Fin n => 1) a‖ = 1 := by
    rw [coeff,norm_prod]
    apply prod_eq_one
    intro j _
    rcases a j with (z|z)|z <;> simp [weightAt]
  rw [e,one_mul]

def plateCost (n h : ℕ) (B C : ℝ) :=
  2^h*(2^h*C)^n*Real.exp (n*B)*(groupBudget n+1)^n

theorem plate_sum (y : 0 < n) (a : 0 ≤ α) {c : ℕ → Fin n → ℂ} (p : 1 ≤ C)
    (v : ∀ j, Window d s h α C (fun t => c t j))
    {F : (Fin n → Choices β) → ℕ → ℂ}
    (u : ∀ w, Window d s h α (Real.exp (n*B-levelsOf w/n/32)) (F w)) :
    Window d s h α (plateCost n h B C) (fun t => ∑ w, coeff (c t) w * F w t) := by
  intro j k z
  rw [variation_sum (fun w t => coeff (c t) w * F w t)]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun w _ =>
    ((coeff_window a p v w).times a (u w)) j k z).trans ?_)
  simp only [sub_eq_add_neg,← neg_div,Real.exp_add,← sum_mul,← mul_sum]
  unfold plateCost
  rw [mul_assoc (2^h*(2^h*C)^n) (Real.exp _)]
  have c₀ : 0 < C := by linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (plate_levels β y)
      (Real.exp_pos _).le) (by positivity)) (by positivity)
end Unpaired

end YMCS.Marked.Shell
end
