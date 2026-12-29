import CloverShellInteriorCore
/-! All permissible integrations have a summable failure probability over the entire history. -/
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

lemma Protection.fails (z : Protection) (hl : 2 ≤ l.val) (d : 1 ≤ P)
    (x : Tube p m₀ P F M) {X₁ Y₁ : Laws (Torus.Cells.fine l M)}
    (v : Forest.ForwardHistory l τ p.r₀ p.r₀ k n (l.val*F) W X₁ Y₁)
    (c : Cut l M) {s : ℝ} (hs : 0 ≤ s) (eq : s = F/τ) :
    ((z.impose l M F c).fail hs).rare W X₁ (P*log F) := by
  obtain ⟨g,w,_⟩ := v.original
  have u := x.1.before hl (by linarith only [d]) v hs
  have t := x.1.end_test (v.next (Cut.whole l M) hs eq (fun _ _ _ _ => rfl))
  exact (z.keep _ _ _ c).rare hs v.process g w u t (by rw [eq]; exact x.pay)

theorem Route.local_loss (a : Route p n F W I J A) (hl : 2 ≤ l.val) (d : 1 ≤ P)
    (x : Tube p m₀ P F M) (h : Integrable T (prior N)) (v : 0 < C)
    (u : ∀ U, ‖T U‖ ≤ ‖W.a U‖ * C) (z : Protection) :
    (A.protectedBy z F).failures T ≤ 2 * (exp (-(P*log F)) * W.reference * C) := by
  induction a with
  | bare =>
    simp only [Channel.protectedBy,Channel.failures]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (exp_pos _).le
      (Laws.reference_pos (Laws.actual_positive ..)).le) v.le)
  | @next n N M B s W X Y A prev c hs eq pass ih =>
    have y := ih (x.back hl) h u
    obtain ⟨g,w,_⟩ := prev.forward.original
    have b := marked_cost w g (prev.protected_fits z) h v u (z.fails hl d x prev.forward c hs eq)
    have e := log_half hl (zero_lt_one.trans x.1.start) d
    rw [Channel.protectedBy,Channel.failures]
    refine (add_le_add y b).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e
      (Laws.reference_pos w).le) v.le]

end MarkFlow

end YMCS.Marked.Shell
end
