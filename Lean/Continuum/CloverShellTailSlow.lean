import CloverShellTailPropagate
/-! Reserve enough exponent at the incoming grid to pay even for a test on the coarser output grid. -/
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

def slower (l : ℕ+) (ρ : ℝ) := ρ / l.val

lemma slow_pos (l : ℕ+) (a : 0 < ρ) : 0 < slower l ρ := by unfold slower; positivity

lemma slow_le (l : ℕ+) (a : 0 < ρ) :
    Forest.rejectionRate l (slower l ρ) ≤ Forest.rejectionRate l ρ := by
  unfold slower Forest.rejectionRate
  gcongr
  exact div_le_self a.le (by exact_mod_cast l.pos)

lemma shift_rate (l : ℕ+) (ρ F : ℝ) :
    Forest.rejectionRate l (slower l ρ) * (l.val*F) = Forest.rejectionRate l ρ * F := by
  unfold slower Forest.rejectionRate
  field_simp

structure Fund (p : Setup l τ k) (ρ F : ℝ) (W : Laws N) (J : Laws M)
    (A : Channel N M) : Prop where
  all : ∀ x, A.debit (Forest.rejectionRate l ρ) W F x →
    x ≤ allowance l ρ F * ‖W.trace‖
  last : (Forest.exterior M p.r₀).variation J ≤ allowance l ρ F * ‖W.trace‖

def FundPath (p : Setup l τ k) (ρ : ℝ) (n : ℕ) (F : ℝ) (W : Laws N) (J : Laws M) :=
  ∃ I, ∃ A : Channel N M, Route p n F W I J A ∧ Fund p ρ F W J A

end MarkFlow

end YMCS.Marked.Shell
end
