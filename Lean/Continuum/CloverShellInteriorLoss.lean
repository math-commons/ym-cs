import CloverShellInteriorDyadic
/-! Sum both endpoint errors on every scale for an actual signed marked insertion. -/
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

lemma Route.thin_loss (a : Route p n F W I J A) (hl : 2 ≤ l.val) (d : 1 ≤ P)
    (x : Light p m₀ P F M) (h : Integrable T (prior N)) (v : 0 < C)
    (u : ∀ U, ‖T U‖ ≤ ‖W.a U‖ * C) :
    (A.thin F).failures T ≤ 4 * (exp (-(P*log F)) * W.reference * C) := by
  induction a with
  | bare =>
    simp only [Channel.thin,Channel.failures]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (exp_pos _).le
      (Laws.reference_pos (Laws.actual_positive ..)).le) v.le)
  | @next n N M B s W X Y A prev c hs eq pass ih =>
    have y := ih (x.back hl) h u
    obtain ⟨g,w,_⟩ := prev.forward.original
    have a := marked_cost w g prev.thin_fits h v u (x.before hl (zero_le_one.trans d) prev.forward hs)
    have b := marked_cost w g prev.thin_fits h v u (x.after prev.forward hs eq)
    have z := (mask_cost (Cut.whole l M) hs (radius B) ((A.thin (l.val*B)).send_int h)).trans
      (add_le_add a (add_le_add (reject_free hs (radius B) _).le b))
    exact trade_pair (log_half hl (zero_lt_one.trans x.start) d) y z (Laws.reference_pos w).le v

theorem Route.thin_total (a : Route p n F W I J A) (hl : 2 ≤ l.val) (d : 1 ≤ P)
    (x : Light p m₀ P F M) (h : Integrable T (prior N)) (v : 0 < C)
    (u : ∀ U, ‖T U‖ ≤ ‖W.a U‖ * C) :
    layerCost (A.thin F) (radius F) T ≤ 5 * (exp (-(P*log F)) * W.reference * C) := by
  obtain ⟨g,w,_⟩ := a.forward.original
  have t := marked_cost w g a.thin_fits h v u (x.end_test a.forward)
  refine (add_le_add (a.thin_loss hl d x h v u) t).trans_eq ?_
  ring

end MarkFlow

end YMCS.Marked.Shell
end
