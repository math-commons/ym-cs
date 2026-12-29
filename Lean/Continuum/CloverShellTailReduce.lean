import CloverShellTailTransport
/-! Pay the fixed factor of six by decreasing the scalar exponent only on sufficiently fine parents. -/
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
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {Y : Field N → ℂ} {f : Comparison.Test N}

lemma Channel.charged_nonneg (A : Channel N M) (W : Laws N) (d F : ℝ) :
    0 ≤ A.charged d W F := by
  induction A generalizing F with
  | stay => exact le_rfl
  | step _ _ _ ih =>
    exact add_nonneg (ih _) (mul_nonneg (Real.exp_pos _).le (event_pos _ _))

lemma Channel.charged_mono (A : Channel N M) (W : Laws N) (h : d ≤ D) (v : 0 ≤ F) :
    A.charged d W F ≤ A.charged D W F := by
  induction A generalizing F with
  | stay => exact le_rfl
  | @step l M s A c hs ih =>
    have u : 0 ≤ (l.val:ℝ)*F := by positivity
    rw [Channel.charged,Channel.charged]
    exact add_le_add (ih u) (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h (by norm_num)) u)) (event_pos _ _))

lemma charge_six (l : ℕ+) (z : 0 < ρ) :
    ∀ᶠ F : ℝ in atTop, 6 * allowance l ρ F ≤ allowance l (ρ/2) F := by
  have h : 0 < Forest.rejectionRate l ρ / 16 := by unfold Forest.rejectionRate; positivity
  filter_upwards [higher (Real.log 6) h] with F e
  have d : Forest.rejectionRate l (ρ/2) = Forest.rejectionRate l ρ/2 := by
    unfold Forest.rejectionRate
    ring
  rw [allowance,allowance,d,← Real.exp_log (by norm_num : (0:ℝ) < 6),← Real.exp_add,Real.exp_le_exp]
  linarith only [e]

end MarkFlow

end YMCS.Marked.Shell
end
