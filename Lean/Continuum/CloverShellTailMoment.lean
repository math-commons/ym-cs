import CloverShellTailRecursion
/-! A discounted conditional second moment suffices for the remaining signed correction. A residual term protects zeros of the scalar. -/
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

theorem moment_event (f : Comparison.Test N) (a : 0 < K)
    (x : Integrable T (prior N)) (y : Integrable Y (prior N))
    (b : Integrable u (prior N)) (e : Integrable v (prior N))
    (r : ∀ U, 0 ≤ u U) (w : ∀ U, 0 ≤ v U)
    (g : ∀ U, f.w U ≠ 0 → (max (‖T U‖ - u U) 0)^2 ≤ v U * ‖Y U‖) :
    ‖signedExcess f K Y T‖ ≤ (∫ U, u U * f.w U ∂prior N) +
      (∫ U, v U * f.w U ∂prior N) / (4*K) := by
  refine (signedExcess_bound f a.le _ _).trans ?_
  have i := x.norm.sub (y.norm.const_mul K)
  have m : Integrable (fun U => max (‖T U‖ - K * ‖Y U‖) 0) (prior N) := by
    refine i.abs.mono' (i.aestronglyMeasurable.sup aestronglyMeasurable_const) ?_
    refine Eventually.of_forall fun U => ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [excessCost,← integral_div,← integral_add (f.weight b) ((f.weight e).div_const _)]
  refine integral_mono (f.weight m) ((f.weight b).add ((f.weight e).div_const _)) fun U => ?_
  change max (‖T U‖ - K * ‖Y U‖) 0 * f.w U ≤ u U * f.w U + v U * f.w U / (4*K)
  by_cases t : f.w U = 0
  · simp [t]
  rw [mul_div_right_comm,← add_mul]
  exact mul_le_mul_of_nonneg_right (tail_quad a (norm_nonneg _) (w U) (g U t) (r U)) (f.lo _)

end MarkFlow

end YMCS.Marked.Shell
end
