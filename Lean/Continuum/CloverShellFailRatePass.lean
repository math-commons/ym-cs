import CloverShellFailRateSplit
/-! A common exponential rate for the first j integrations on any admissible forward route. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)

def earlyRate (l : ℕ+) (ρ : ℝ) (j : ℕ) :=
  Forest.rejectionRate l ρ / (l.val:ℝ)^(j-1)

lemma Regime.two (r : Regime p m₀ ρ) : 2 ≤ l.val := by have := r.base; omega

lemma early_pos (l : ℕ+) (s : 0 < ρ) (j : ℕ) : 0 < earlyRate l ρ j := by
  unfold earlyRate Forest.rejectionRate
  positivity

lemma early_rate {j : ℕ} (a : n < j) (b : 0 < β) (s : 0 < ρ) (l : ℕ+) :
    earlyRate l ρ j * (β*l.val^n) ≤ Forest.rejectionRate l ρ * β := by
  have h : (1:ℝ) ≤ l.val := by exact_mod_cast l.pos
  have z : 0 < Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  rw [earlyRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < (l.val:ℝ)^(j-1)),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega : n ≤ j-1))
    (mul_pos z b).le

theorem next_bound {j : ℕ} {X Y : Laws (Torus.Cells.fine l M)} {s : ℝ} {A : Channel N (Torus.Cells.fine l M)}
    (r : Regime p m₀ ρ) (e : Forest.ReturnRange l τ p.r₀ p.r₀ k m₀.val V ρ B)
    (prev : Route p n (l.val*B) W X Y A) (c : Cut l M)
    (hs : 0 ≤ s) (eq : s = B/τ) (pass : Forest.Forward c p.r₀ p.r₀)
    (tall : Forest.Tall m₀.val M) (size : Forest.count M ≤ V*B^3)
    (h : Integrable T (prior N)) (v : 0 < C) (d : ∀ U, ‖T U‖ ≤ ‖W.a U‖ * C)
    (a : n < j) (t : β = (l.val*B)*(l.val:ℝ)^n) :
    eventCost (c.fail hs) (A.send T) ≤ Real.exp (-(earlyRate l ρ j * β)) * W.reference * C := by
  have f := e.fail r.two p.small.le prev.forward tall size pass hs eq
  obtain ⟨g,w,_⟩ := prev.forward.original
  refine (marked_cost w g prev.fits.1 h v d f).trans ?_
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one e.large
  rw [t]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (early_rate a (by positivity) r.saving l)))
    (Laws.reference_pos w).le) v.le

end MarkFlow

end YMCS.Marked.Shell
end
