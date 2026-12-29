import CloverShellTailRare
/-! All restricted intermediate integrals use the original signed density. Only the error is compared to the positive reference. -/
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

lemma Route.mask_loss (a : Route p n F W I J A) (r : Regime p m₀ ρ)
    (b : Funded p m₀ ρ F M) (h : Integrable T (prior N)) (v : 0 < C)
    (d : ∀ U, ‖T U‖ ≤ ‖W.a U‖ * C) :
    layerCost (A.trim p.r₀) p.r₀ T ≤
      7 * (Real.exp (-(Forest.rejectionRate l ρ * F)) * W.reference * C) := by
  obtain ⟨g,w,_⟩ := a.forward.original
  have t := marked_cost w g (a.trim_fits p.r₀) h v d (b.2.2.2.2 a.forward)
  refine (add_le_add (a.mask_failure r b h v d) t).trans_eq ?_
  ring

lemma masked_read (a : Eligible p m₀ ρ n F q J A₁) (r : Regime p m₀ ρ)
    (b : Funded p m₀ ρ F M) (v : 0 < C) (h : Continuous T₁) (d : ∀ U, ‖T₁ U‖ ≤ C) :
    ‖expectation (beta 1 q.a) k T₁ - retainedRead p q (A₁.trim p.r₀) T₁‖ ≤
      7 * (Real.exp (-(Forest.rejectionRate l ρ * F)) * (initLaw q k).reference * C) /
        ‖num q k‖ := by
  obtain ⟨I,z⟩ := a.linked
  have e := retained_bound p q (A₁.trim p.r₀) h 0
  simp only [sub_zero] at e
  exact e.trans (div_le_div_of_nonneg_right
    (z.mask_loss r b (inserted_int (beta 1 q.a) k h) v (fun U => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (d U) (norm_nonneg _))) (norm_nonneg _))

end MarkFlow

end YMCS.Marked.Shell
end
