import CloverShellAcceptedGeometric
/-! In positive reference units the marked layer estimate holds for every fixed positive volume and every depth. -/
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

theorem Route.all_failures (a : Route p n F W I J A) (r : Regime p m₀ ρ)
    (b : Suitable p m₀ ρ F M) (u : Real.log 2 ≤ Forest.rejectionRate l ρ * F)
    (h : Integrable T (prior N)) (v : 0 < C) (d : ∀ U, ‖T U‖ ≤ ‖W.a U‖ * C) :
    A.failures T ≤ Real.exp (-(Forest.rejectionRate l ρ * F)) * W.reference * C := by
  induction a with
  | bare =>
    exact (mul_pos (mul_pos (Real.exp_pos _) (Laws.reference_pos
      (Laws.actual_positive _ _ _))) v).le
  | @next n N M B s W X Y A prev c hs eq pass ih =>
    have back := b.back r
    obtain ⟨tall,V,size,ok⟩ := b
    have good := ok B le_rfl
    have hb := zero_lt_one.trans_le good.large
    have hu : B ≤ (l.val:ℝ)*B :=
      le_mul_of_one_le_left hb.le (by exact_mod_cast l.pos)
    have q := r.saving
    have z : 0 < Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
    have first := ih back (u.trans (mul_le_mul_of_nonneg_left hu z.le)) h d
    obtain ⟨g,w,_⟩ := prev.forward.original
    have f := good.fail r.two p.small.le prev.forward tall size pass hs eq
    have last := marked_cost w g prev.fits.1 h v d f
    rw [Channel.failures]
    refine (add_le_add first last).trans ?_
    rw [← two_mul,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (two_costs r hb u) (Laws.reference_pos w).le) v.le

lemma Route.all_costs (a : Route p n F W I J A) (r : Regime p m₀ ρ)
    (b : Suitable p m₀ ρ F M) (u : Real.log 2 ≤ Forest.rejectionRate l ρ * F)
    (f : (Forest.exterior M p.r₀).rare W I (Forest.rejectionRate l ρ * F))
    (h : Integrable T (prior N)) (v : 0 < C) (d : ∀ U, ‖T U‖ ≤ ‖W.a U‖ * C) :
    layerCost A p.r₀ T ≤ 2 * (Real.exp (-(Forest.rejectionRate l ρ * F)) * W.reference * C) := by
  obtain ⟨g,w,_⟩ := a.forward.original
  rw [layerCost,two_mul]
  exact add_le_add (a.all_failures r b u h v d) (marked_cost w g a.fits.1 h v d f)

end MarkFlow

end YMCS.Marked.Shell
end
