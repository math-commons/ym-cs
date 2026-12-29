import CloverShellTailZero
/-! Keep the survival probability in the contraction of the old discrepancy, including where the new scalar density vanishes. -/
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
variable {X₀ Y₀ : Field (Torus.Cells.fine l M) → ℂ} {s₀ : ℝ}

lemma mask_fiber (c : Cut l M) (t : ℝ) (hs : 0 ≤ s₀)
    (x : Integrable X₀ (prior _)) (y : Integrable Y₀ (prior _)) (V : Field M) :
    ‖c.applyK s₀ Y₀ V - (maskCut c t).applyK s₀ X₀ V‖ ≤
    (maskCut c t).applyK s₀ (fun U => ‖Y₀ U - X₀ U‖) V +
      (maskCut c t).reject.applyK s₀ (fun U => ‖Y₀ U‖) V := by
  let a := maskCut c t
  have h := c.fiber hs y V
  have k := a.fiber hs x V
  have h₁ : Integrable (fun U => a.K s₀ U V • ‖Y₀ U - X₀ U‖) (prior _) :=
    a.fiber hs (y.sub x).norm V
  have h₂ := a.reject.fiber hs y.norm V
  unfold Cut.applyK
  rw [← integral_sub h k,← integral_add h₁ h₂]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (h.sub k).norm (h₁.add h₂) fun U => ?_)
  change ‖c.K s₀ U V • Y₀ U - a.K s₀ U V • X₀ U‖ ≤
    a.K s₀ U V • ‖Y₀ U - X₀ U‖ + a.reject.K s₀ U V • ‖Y₀ U‖
  by_cases z : U ∈ Laws.flatSet _ t ∧ V ∈ Laws.flatSet _ t
  · have e : a.K s₀ U V = c.K s₀ U V := by simp [a,Cut.K,maskCut,z.1,z.2]
    rw [e,← smul_sub,norm_smul,Real.norm_of_nonneg (c.nn _ _ _)]
    exact le_add_of_nonneg_right (mul_nonneg (a.reject.nn _ _ _) (norm_nonneg _))
  have b : a.accept U V = 0 := if_neg z
  have e : a.K s₀ U V = 0 := by rw [Cut.K,b,mul_zero]
  rw [e,zero_smul,zero_smul,sub_zero,zero_add,norm_smul,
    Real.norm_of_nonneg (c.nn _ _ _),smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [Cut.K,Cut.reject,b,sub_zero,mul_one]
  exact mul_le_of_le_one_right (Cut.kernel_nn _ _ _) (c.hi U V)

end MarkFlow

end YMCS.Marked.Shell
end
