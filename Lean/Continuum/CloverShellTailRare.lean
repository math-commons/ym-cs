import CloverShellTailUnion
/-! The positive references control every failure after imposing the two masks, uniformly over depth. -/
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

lemma Route.mask_failure (a : Route p n F W I J A) (r : Regime p m₀ ρ)
    (b : Funded p m₀ ρ F M) (h : Integrable T (prior N)) (v : 0 < C)
    (d : ∀ U, ‖T U‖ ≤ ‖W.a U‖ * C) :
    (A.trim p.r₀).failures T ≤
      6 * (Real.exp (-(Forest.rejectionRate l ρ * F)) * W.reference * C) := by
  induction a with
  | bare =>
    simp only [Channel.trim,Channel.failures]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Laws.reference_pos (Laws.actual_positive ..)).le) v.le)
  | @next n N M B s W X Y A prev c hs eq pass ih =>
    have y := ih (b.back r) h d
    obtain ⟨g,w,_⟩ := prev.forward.original
    have u (i : Gate) := marked_cost w g (prev.trim_fits p.r₀) h v d
      (i.rare r b prev.forward c hs eq pass)
    simp only [shift_rate] at u
    have z := (mask_cost c hs p.r₀ ((A.trim p.r₀).send_int h)).trans
      (add_le_add (u .before) (add_le_add (u .reject) (u .after)))
    have t := two_costs r (zero_lt_one.trans_le (p.large.trans b.2.1)) b.2.2.2.1
    have x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t
      (Laws.reference_pos w).le) v.le
    rw [Channel.trim,Channel.failures]
    refine (add_le_add y z).trans ?_
    linarith only [x]

end MarkFlow

end YMCS.Marked.Shell
end
