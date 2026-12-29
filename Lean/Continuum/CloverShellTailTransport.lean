import CloverShellTailCombine
/-! Move all three estimates to the masked trajectory, with the signed discrepancy on the terminal grid at the same time. -/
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

lemma Channel.transport (A : Channel N M) (W : Laws N) (t : ℝ) (j : 0 ≤ d) (v : 0 ≤ F) :
    (A.trim t).charged d W F +
      Real.exp (d/16*F) * total (A.send W.a - (A.trim t).send W.a) ≤
        2 * A.masks d t W F := by
  induction A generalizing F with
  | stay =>
    simp [Channel.trim,Channel.charged,total,Channel.masks,Channel.toll]
  | @step l M s A c hs ih =>
    have a := mask_balance c t hs ((A.trim t).send_int W.ia) (A.send_int W.ia)
    have b := mask_step c hs A W d t F
    have k : F ≤ (l.val:ℝ)*F := le_mul_of_one_le_left v (by exact_mod_cast l.pos)
    have i := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left k (div_nonneg j (by norm_num : (0:ℝ) ≤ 16)))
    rw [Channel.trim,Channel.charged]
    exact finish_step a b (ih (v.trans k)) (total_pos _) (Real.exp_pos _).le i

end MarkFlow

end YMCS.Marked.Shell
end
