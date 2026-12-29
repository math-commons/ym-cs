import CloverShellInteriorLift
/-! Inside the terminal chart every free-link integral depends only on the input insertion on the prescribed small-link patch. -/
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
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}
variable {rule : Protection}
open Torus.Vacuum.Slice

lemma Route.local_free {Y : Field N → ℂ} (z : Route p n F W I J A) (hl : 32 ≤ l.val) (u : (l.val:ℝ) ≤ F)
    (b : 0 < Forest.slack l t F) {V : Field M} (v : Small (Forest.slack l t F) V)
    (c : ∀ U, Small t U → T U = Y U) :
    A.freeSend T F V = A.freeSend Y F V := by
  induction z with
  | bare =>
    have k : 1 < (l.val:ℝ) := by exact_mod_cast (by omega : 1 < l.val)
    exact c _ (small_mono v (sub_le_self _ (mul_nonneg zero_le_two (Forest.free_pos l (k.trans_le u)).le)))
  | @next n N M B s W X Z A _ q hs _ _ ih =>
    rw [Channel.freeSend,Channel.freeSend]
    have k : 1 < (l.val:ℝ) := by exact_mod_cast (by omega : 1 < l.val)
    have j := u.trans (le_mul_of_one_le_left (zero_lt_one.trans (k.trans_le u)).le k.le)
    apply setIntegral_congr_fun ((Forest.coreWindow l M B).measurable_fiber V)
    intro a ha
    obtain ⟨e,g⟩ := Forest.restored_small hl u b v ha
    exact congrArg (fun z : ℂ => kernel l M s (restore l M a) V • z) (ih j e g c)

end MarkFlow

end YMCS.Marked.Shell
end
