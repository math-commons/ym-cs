import CloverShellFailRateBalanced
/-! Remove the origin density from the weighted conditional error. Normalize by the original signed trace instead. -/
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

def averageCost (p : Setup l τ k) (q : Mesh 1) (J : Laws M) (f : Field M → ℂ) :=
  (∫ U, ‖(J.inner p.r₀).a U * f U‖ ∂prior M) / ‖num q k‖

lemma average_eq (p : Setup l τ k) (q : Mesh 1) (J : Laws M) (f : Field M → ℂ)
    (u : J.a 1 ≠ 0) :
    ‖J.a 1 / num q k‖ * cost p J f = averageCost p q J f := by
  have r (U : Field M) : reducedAt p J U * f U = ((J.inner p.r₀).a U * f U) / J.a 1 := by
    by_cases h : U ∈ Laws.flatSet M p.r₀ <;>
      simp [reducedAt,Laws.inner,h,div_mul_eq_mul_div]
  simp only [cost,r,norm_div,integral_div,averageCost]
  rw [div_mul_div_comm,mul_comm ‖num q k‖,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr u)]

lemma Chosen.weighted (c : Chosen p m₀ ρ n m F q s A₁ A₂ J I ε) (f : Field M → ℂ) :
    ‖I.a 1 / num s k‖ * cost p J f ≤ 8 * averageCost p q J f := by
  have u := (div_le_iff₀ (norm_pos_iff.mpr c.old.origin)).mp c.ratio
  rw [← average_eq p q J f c.old.origin,norm_div (J.a 1),← mul_assoc,← mul_div_assoc,
    mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right u (integral_nonneg fun _ => norm_nonneg _)

end MarkFlow

end YMCS.Marked.Shell
end
