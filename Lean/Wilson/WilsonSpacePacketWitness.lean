import WilsonSpacePacketActivity
/-!
# A direct microscopic criterion for a dynamical thermal signal
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked

open scoped ENNReal
variable {s t θ : ℝ} {p q S : ℕ} {v : ℤ → ℝ}

open Time
variable {N : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N i)}
    {k : ℕ} {W : ℕ → ℕ → ℝ → ℂ} (r : MatrixLimit N b k C θ W)

open Time.Beam
variable {μ : FiniteMeasure Band}


def contrast (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ)
    (C : ∀ i, ℕ → Spatial (N i)) (p i : ℕ) :=
  (∫ t, slots N b k C p p i (t,t) ∂clock).re -
    (slots N b k C p p i (1/2,1/2)).re

include r

theorem contrast_limit (p : ℕ) (lt : θ < 1) :
    Tendsto (contrast N b k C p) atTop (𝓝 (excess (fun t => (W p p t).re))) := by
  have a : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have v := (Complex.continuous_re.continuousAt.tendsto.comp
    (trace_converges r p p lt)).sub (Complex.continuous_re.continuousAt.tendsto.comp
      (tends_slots r p p a a))
  have d : Integrable (W p p) clock := r.integrable p p
  convert v using 2
  · rfl
  have u : Integrable (fun t => W p p t - 1) clock := d.sub (integrable_const (1:ℂ))
  change (∫ t, (W p p t).re - (W p p (1/2)).re ∂clock) =
    (∫ t, W p p t - 1 ∂clock).re - (W p p ((1/2+1/2)/2) - 1).re
  rw [show (1/2+1/2:ℝ)/2=1/2 by norm_num,show (∫ t, W p p t - 1 ∂clock).re =
    (∫ t, (W p p t - 1).re ∂clock) from (integral_re u).symm]
  have z : (∫ _t, (W p p (1/2) - 1).re ∂clock) = (W p p (1/2) - 1).re := by
    simp [clock,Measure.real,Real.volume_Ioo]
  rw [← z,← integral_sub (show Integrable (fun t => (W p p t - 1).re) clock from u.re) (integrable_const _)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp

theorem contrast_iff (p : ℕ) (lt : θ < 1) (h : Spectral (fun t => (W p p t).re) μ) :
    Active μ ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, ε ≤ contrast N b k C p i := by
  have e := contrast_limit r p lt
  rw [← excess_iff h (Complex.continuous_re.comp_continuousOn (r.cont p p)) (show Integrable _ clock from r.integrable p p).re]
  constructor
  · intro y
    obtain ⟨δ,d,z⟩ := exists_between y
    exact ⟨δ,d,e.eventually (le_mem_nhds z)⟩
  rintro ⟨δ,d,z⟩
  exact d.trans_le (ge_of_tendsto e z)

#print axioms contrast_limit
#print axioms contrast_iff
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
