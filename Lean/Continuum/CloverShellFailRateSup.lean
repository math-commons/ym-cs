import CloverShellFailRateShift
/-! Bound the normalized integral by a pointwise estimate on the terminal flat set. The factor is independent of the input depth. -/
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

lemma Proportional.average (a : Proportional p J (num q k) C) (y : 0 ≤ K)
    {f : Field M → ℂ} (b : ∀ U ∈ Laws.flatSet M p.r₀, ‖f U‖ ≤ K) :
    averageCost p q J f ≤ C * K := by
  have z := norm_pos_iff.mpr (grid_nz k q)
  apply (div_le_iff₀ z).mpr
  have u := ((J.inner p.r₀).ia.norm).mul_const K
  have t : (∫ U, ‖(J.inner p.r₀).a U * f U‖ ∂prior M) ≤
      ∫ U, ‖(J.inner p.r₀).a U‖ * K ∂prior M := by
    refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) u (.of_forall fun U => ?_)
    by_cases h : U ∈ Laws.flatSet M p.r₀
    · simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (b U h) (norm_nonneg _)
    simp [Laws.inner,h]
  rw [integral_mul_const] at t
  refine t.trans ((mul_le_mul_of_nonneg_right ((J.inner_mass _).trans a.total) y).trans_eq ?_)
  rw [mul_right_comm]

end MarkFlow

end YMCS.Marked.Shell
end
