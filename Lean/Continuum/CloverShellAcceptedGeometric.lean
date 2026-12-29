import CloverShellAcceptedPhysical
/-! Sum all rare costs using the geometric growth of the inverse couplings, for arbitrary volumes and admissible forward histories. -/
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

lemma Suitable.back (x : Suitable p m₀ ρ F M) (r : Regime p m₀ ρ) :
    Suitable p m₀ ρ (l.val*F) (Torus.Cells.fine l M) := by
  obtain ⟨tall,V,size,ok⟩ := x
  have b := zero_lt_one.trans_le (ok F le_rfl).large
  have hu : F ≤ (l.val:ℝ)*F := le_mul_of_one_le_left b.le (by exact_mod_cast l.pos)
  refine ⟨fun i => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Forest.tall_prev r.two tall i),V,?_,fun z hz => ok z (hu.trans hz)⟩
  rw [Forest.count_dilation,mul_pow]
  exact (mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ (l.val:ℝ)^3)).trans_eq
    (by ring)

lemma two_costs (r : Regime p m₀ ρ) (h : 0 < F)
    (u : Real.log 2 ≤ Forest.rejectionRate l ρ * F) :
    2 * Real.exp (-(Forest.rejectionRate l ρ * (l.val*F))) ≤
      Real.exp (-(Forest.rejectionRate l ρ * F)) := by
  have t := r.saving
  have z : 0 < Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  have b : (2:ℝ) * F ≤ l.val * F :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast r.two) h.le
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_add,Real.exp_le_exp]
  linarith only [u,mul_le_mul_of_nonneg_left b z.le]

end MarkFlow

end YMCS.Marked.Shell
end
