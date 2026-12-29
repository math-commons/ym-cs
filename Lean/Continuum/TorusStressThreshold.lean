import TorusStressRatio
/-! An energy bound at finite cutoff is expressed by a weight inequality that includes missing states. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}

def suppressed (k : ℤ) (i : ℕ) (μ : ℝ) (q : Mesh 1) :=
  direct k q i ≤ exp (-μ*q.a) * direct k q 0

lemma test_power (k : ℤ) (i : ℕ) (μ : ℝ) (q : Mesh 1) (a : 0 < direct k q 0) :
    suppressed k i μ q ↔ relativePower k i q ≤ exp (-μ * lengths q 2) := by
  have b : 0 ≤ direct k q i := (bare_valid k _ _ (beta_pos q).le).1 i
  have e : exp (-μ * lengths q 2) = exp (-μ*q.a) ^ (q.sides 2).val := by
    rw [← exp_nat_mul,lengths]
    ring_nf
  rw [suppressed,← div_le_iff₀ a,e,relativePower]
  exact (pow_le_pow_iff_left₀ (div_nonneg b a.le) (exp_pos _).le (q.sides 2).property.ne').symm

lemma threshold_limit (x y μ : ℝ) :
    Tendsto (fun q => exp (-μ * lengths q 2)) (cutFilter x y 1) (𝓝 (exp (-μ))) := by
  have h : Tendsto (fun q => lengths q 2) (cutFilter x y 1) (𝓝 1) :=
    tendsto_pi_nhds.mp (mesh_axes (cell 1 x y)).2 2
  simpa only [mul_one] using (h.const_mul (-μ)).rexp

lemma direct_top (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (r : 0 < x) (s : 0 < y) : ∀ᶠ q in cutFilter x y 1, 0 < direct k q 0 :=
  ((spacing_limit f S one_pos r s 0 (S.heat _ _ r s).top).1).mono fun _ v => v.1

end YMCS.Marked.Stress
end
