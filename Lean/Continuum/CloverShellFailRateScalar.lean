import CloverShellFailRateUniform
/-! Recover the difference of the anchored integrals at the relative tolerance of the comparison. -/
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

lemma Relative.scalars (v : Relative p J I ε) :
    ‖reducedZ p I - reducedZ p J‖ ≤ ε * ((J.inner p.r₀).mass / ‖J.a 1‖) := by
  have r (K : Laws M) : reducedAt p K = fun U => (K.inner p.r₀).a U / K.a 1 := by
    funext U
    by_cases h : U ∈ Laws.flatSet M p.r₀ <;> simp [reducedAt,Laws.inner,h]
  have h (K : Laws M) : Integrable (reducedAt p K) (prior M) := by
    rw [r]
    exact (K.inner p.r₀).ia.div_const _
  rw [reducedZ,reducedZ,← integral_sub (h I) (h J)]
  have e := integral_mono ((h I).sub (h J)).norm ((h J).norm.const_mul ε) v
  refine (norm_integral_le_integral_norm _).trans (e.trans_eq ?_)
  simp only [r,norm_div,integral_const_mul,integral_div,Laws.mass]

lemma Proportional.transfer (a : Proportional p J Z₁ C) (v : Relative p J I ε)
    (u : J.a 1 ≠ 0) (e : 0 ≤ ε) (b : ε * C ≤ 1/4) :
    ‖Z₁‖ / 4 ≤ ‖reducedZ p I‖ * ‖J.a 1‖ := by
  have t := norm_pos_iff.mpr u
  have y := norm_sub_norm_le (reducedZ p J) (reducedZ p I)
  rw [norm_sub_rev] at y
  have z := mul_le_mul_of_nonneg_right (y.trans v.scalars) t.le
  rw [sub_mul,reduced_formula p J,norm_div,div_mul_cancel₀ _ t.ne',mul_assoc,
    div_mul_cancel₀ _ t.ne'] at z
  have g := (J.inner_mass p.r₀).trans a.total
  have h := mul_le_mul_of_nonneg_left g e
  rw [← mul_assoc] at h
  linarith only [a.lower,z,h,mul_le_mul_of_nonneg_right b (norm_nonneg Z₁)]

end MarkFlow

end YMCS.Marked.Shell
end
