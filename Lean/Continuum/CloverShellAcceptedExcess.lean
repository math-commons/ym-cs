import CloverShellFailRateRareSigned
/-! Event cost beyond a chosen relative size. The excess also counts the full marked density on the zero locus. -/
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

def excess (J : Laws M) (f : Comparison.Test M) (K : ℝ) (S : Field M → ℂ) :=
  ∫ U, max (‖S U‖ - K * ‖J.a U‖) 0 * f.w U ∂prior M

lemma excess_split (J : Laws M) (f : Comparison.Test M) (K : ℝ)
    {S : Field M → ℂ} (h : Integrable S (prior M)) :
    eventCost f S ≤ K * f.variation J + excess J f K S := by
  have u := f.weight J.ia.norm
  have x := h.norm.sub (J.ia.norm.const_mul K)
  have hh : Integrable (fun U => max (‖S U‖ - K * ‖J.a U‖) 0) (prior M) := by
    refine x.abs.mono' (x.aestronglyMeasurable.sup aestronglyMeasurable_const) ?_
    refine Eventually.of_forall fun U => ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have v := f.weight hh
  rw [Comparison.Test.variation,← integral_const_mul,excess,← integral_add (u.const_mul K) v]
  apply integral_mono (f.weight h.norm) ((u.const_mul K).add v)
  intro U
  change ‖S U‖ * f.w U ≤ K * (‖J.a U‖ * f.w U) + max (‖S U‖ - K * ‖J.a U‖) 0 * f.w U
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [le_max_left (‖S U‖ - K * ‖J.a U‖) 0]) (f.lo U)

end MarkFlow

end YMCS.Marked.Shell
end
