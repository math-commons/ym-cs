import CloverShellAcceptedPropagate
/-! Record both an exponential moment of all cut losses on a single path and the remaining terminal exterior. -/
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

def allowance (l : ℕ+) (ρ F : ℝ) := Real.exp (-(Forest.rejectionRate l ρ / 8 * F))

structure Guarded (p : Setup l τ k) (ρ : ℝ) (F : ℝ) (W : Laws N) (J : Laws M)
    (A : Channel N M) : Prop where
  layers : A.charged (Forest.rejectionRate l ρ) W F ≤ allowance l ρ F * ‖W.trace‖
  last : (Forest.exterior M p.r₀).variation J ≤ allowance l ρ F * ‖W.trace‖

def Covered (p : Setup l τ k) (ρ : ℝ) (n : ℕ) (F : ℝ) (W : Laws N) (J : Laws M) :=
  ∃ I, ∃ A : Channel N M, Route p n F W I J A ∧ Guarded p ρ F W J A

lemma cover_signed {Y : ℝ} (h : 0 < F)
    (b : relativeMass l k M F n Y ≤ allowance l ρ F) :
    Y ≤ allowance l ρ F * ‖(Combined.Axial.source l k M F n).trace‖ := by
  rw [relativeMass,← Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n)] at b
  exact (div_le_iff₀ (source_pos l k M h n)).mp b

end MarkFlow

end YMCS.Marked.Shell
end
