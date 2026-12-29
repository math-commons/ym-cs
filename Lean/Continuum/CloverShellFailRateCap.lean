import CloverShellFailRateProduce
/-! Signed logarithm control for two simultaneous guided histories on a common terminal lattice. -/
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
open YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ}

lemma guided_cap (ht : 0 < τ) (g : Tracing p γ D P H₀) (v : SignedTest p γ D P H₀) :
    ∃ B₀ : ℝ, ∀ B : ℝ, ∀ M : Shape, ∀ ε : ℝ, 0 < ε → ∃ d : ℕ,
      ∀ F, B₀ ≤ F → F ≤ B → Forest.Tall p.m M → ∀ n n' : ℕ, d ≤ n → d ≤ n' →
        ∃ J J' : Laws M, ReadAt p γ D M F n J ∧ ReadAt p γ D M F n' J' ∧
          Guided p n F J ∧ Guided p n' F J' ∧
          ∀ u, ‖perLog p J' u - perLog p J u‖ ≤ ε := by
  obtain ⟨k,μ,w⟩ := g.budget
  obtain ⟨B₀,h⟩ := v
  refine ⟨max B₀ p.B,?_⟩
  intro B M ε e
  have sq := Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge.classical_cube g.gate.pos (fun n => (g.limits n).1) P M
  have c := Forest.count_pos M
  have i := half_pos (mul_pos c e)
  obtain ⟨a,s⟩ := classical_paid g.gate sq γ D B H₀ i
  obtain ⟨b,t⟩ := h B M _ i
  refine ⟨max 1 (max a b),?_⟩
  intro F f y tall n n' x z
  obtain ⟨m,q⟩ := max_le_iff.mp f
  obtain ⟨r,d⟩ := max_le_iff.mp x
  obtain ⟨r',d'⟩ := max_le_iff.mp z
  obtain ⟨J,X,l,g₁⟩ := guided_produce g.ready q n M ht tall
  obtain ⟨J',X',l',g₂⟩ := guided_produce g.ready q n' M ht tall
  refine ⟨J,J',l.read,l'.read,g₁,g₂,fun u => ?_⟩
  have j := s F q y n n' (max_le_iff.mp d).1 (max_le_iff.mp d').1 l l' u
  have j' := t F m q y n n' (max_le_iff.mp d).2 (max_le_iff.mp d').2 l l' u
  rw [← mul_le_mul_iff_right₀ c,show Forest.count M = ‖(Forest.count M : ℂ)‖ by
    rw [Complex.norm_real,Real.norm_of_nonneg c.le],← norm_mul,l.D1 g.gate w r l' r',
    split_cost,split_cost,add_sub_add_comm,Complex.norm_real,Real.norm_of_nonneg c.le]
  exact (norm_add_le ..).trans ((add_le_add j j').trans (add_halves _).le)

end MarkFlow

end YMCS.Marked.Shell
end
