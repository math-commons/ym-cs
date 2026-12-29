import CloverShellAcceptedCorrected
/-! Use the original complex partition function and allow arbitrary growth of the insertion. -/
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

def correctedRead (p : Setup l τ k) (ρ F : ℝ) (q : Mesh 1) (A : Channel q.sides M)
    (T : Field q.sides → ℂ) :=
  restored p ρ F (initLaw q k) A (fun U => density (beta 1 q.a) k U * T U) / num q k

theorem Guarded.accuracy (a : Guarded p ρ F (initLaw q k) J A₁)
    (b : A₁.send (density (beta 1 q.a) k) = J.a) (h : Continuous T₁) :
    ‖expectation (beta 1 q.a) k T₁ - correctedRead p ρ F q A₁ T₁‖ ≤ stopLoss l ρ F := by
  have z : 0 < ‖num q k‖ := norm_pos_iff.mpr (grid_nz k q)
  rw [expectation,correctedRead,num,← sub_div,norm_div]
  apply (div_le_iff₀ z).mpr
  exact a.restored_gap b (density_continuous (beta 1 q.a) k).measurable
    (inserted_int _ _ h) ((density_continuous _ _).mul h).measurable

end MarkFlow

end YMCS.Marked.Shell
end
