import CloverShellInteriorActual
/-! All three families of defects shrink. Every fixed positive admissibility threshold is eventually respected at every prior step. -/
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
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}
variable {rule : Protection}

theorem radius_zero : Tendsto radius atTop (𝓝 0) := by
  have t := (isLittleO_log_rpow_rpow_atTop 2 (zero_lt_one : (0:ℝ) < 1)).tendsto_div_nhds_zero
  unfold radius
  simpa only [Real.rpow_one, Real.rpow_two] using t

lemma core_inside (δ : ℝ) (h : 0 < δ) :
    ∀ᶠ F : ℝ in atTop, ∀ B ≥ F, ∀ (l : ℕ+) (M : Shape)
      (U : Field (Torus.Cells.fine l M)) (V : Field M),
      (coreCut l M B).accept U V ≠ 0 →
      Forest.flat δ U ∧ Forest.flat δ V ∧
        ∀ e, Torus.Vacuum.defect ((V * (Torus.Vacuum.predict l M U)⁻¹) e) ≤ δ := by
  obtain ⟨a,w⟩ := eventually_atTop.mp (radius_zero.eventually (gt_mem_nhds h))
  filter_upwards [eventually_ge_atTop a] with F y B g l M U V s
  have t := (w B (y.trans g)).le
  change (if U ∈ Laws.flatSet _ (radius B) ∧ V ∈ Laws.flatSet _ (radius B) then
    (Forest.guardNoise l M (radius B)).accept U V else 0) ≠ 0 at s
  split at s
  · next e =>
    have a : Forest.flat (radius B) U := e.1
    have b : Forest.flat (radius B) V := e.2
    refine ⟨fun x i j => (a x i j).trans t,fun x i j => (b x i j).trans t,?_⟩
    unfold Forest.guardNoise at s
    simp only at s
    split at s
    · next v => exact fun i => (v i).trans t
    exact False.elim (s rfl)
  exact False.elim (s rfl)

end MarkFlow

end YMCS.Marked.Shell
end
