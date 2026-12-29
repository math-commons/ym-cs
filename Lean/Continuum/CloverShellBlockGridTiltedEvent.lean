import CloverShellBlockGridSquare
/-! The unmarked signed tilt pays for each rejected marked event up to one local second moment. -/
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
variable {f : Comparison.Test M} {S : Field M → ℂ} {V : Field M → ℝ}
variable {c θ H : ℝ} {y : Field M → ℝ} {φ : Field M → ℂ}

theorem tilted_event (h : Integrable S (prior M))
    (v : Integrable V (prior M)) (p : ∀ U, 0 ≤ V U)
    (q : ∀ U, f.w U ≠ 0 → ‖S U‖^2 ≤ V U * ‖J.a U‖)
    (r : Run W I J) (w : W.positive) (g : W.good)
    (a : LocalTilt J f c θ y) (b : Tilt W J H y)
    (d : f.rare W I D) (lo : 0 ≤ θ) (hi : θ ≤ 1) :
    eventCost f S ≤ Real.sqrt ((∫ U, V U * f.w U ∂prior M) *
      (Real.exp (c + θ*H - (1-θ)*D) * W.scale J)) := by
  have t := (div_le_iff₀ (Laws.scale_pos w J)).mp (a.bound w r g b d lo hi)
  exact Real.le_sqrt_of_sq_le ((event_square f h v p q).trans
    (mul_le_mul_of_nonneg_left t (integral_nonneg fun U => mul_nonneg (p U) (f.lo U))))

lemma event_triangle (f : Comparison.Test M) (h : Integrable S (prior M))
    {G : Field M → ℂ} (u : Integrable G (prior M)) :
    eventCost f S ≤ eventCost f (S - G) + eventCost f G := by
  unfold eventCost
  rw [← integral_add (f.weight (h.sub u).norm) (f.weight u.norm)]
  apply integral_mono (f.weight h.norm) ((f.weight (h.sub u).norm).add (f.weight u.norm))
  intro U
  change ‖S U‖ * f.w U ≤ ‖S U - G U‖ * f.w U + ‖G U‖ * f.w U
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)) (f.lo _)
end MarkFlow

end YMCS.Marked.Shell
end
