import WilsonSpacePacketRealization
/-!
# Uncut time averages converge in operator norm through both contacts
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

open scoped ENNReal
variable {s t θ : ℝ} {p q : ℕ}

variable (d : ∀ i j, IntegrableOn (W i j) (Set.Ioo 0 1)) 
  {f j : ℝ → ℂ}
variable [CompleteSpace E]
open Time
variable {N : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N i)}
    {k : ℕ} (r : MatrixLimit N b k C θ W)


include r u

theorem Represents.read_error (p q : ℕ) (lt : θ < 1) :
    ∀ᶠ i in atTop, ∀ f j : Lp ℂ 2 clock,
      ‖reading (slots N b k C p q i) f j -
        ⟪u.source r.integrable q f,u.source r.integrable p j⟫_ℂ‖ ≤
      ‖f‖ * ‖j‖ * Real.sqrt (∫ x, ‖slots N b k C p q i x - block W p q x‖^2 ∂both) := by
  filter_upwards [slots_L2 r p q lt] with i h
  intro f j
  rw [← u.read_limit r p q lt]
  have e := reading_error (Lp.memLp f) (Lp.memLp j) h (block_L2 r p q lt)
  rw [Lp.norm_toLp,Lp.norm_toLp] at e
  exact e

theorem Represents.read_uniform (p q : ℕ) (lt : θ < 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f j : Lp ℂ 2 clock,
      ‖reading (slots N b k C p q i) f j -
        ⟪u.source r.integrable q f,u.source r.integrable p j⟫_ℂ‖ ≤ ‖f‖ * ‖j‖ * ε := by
  have l : Real.sqrt 0 < ε := by rwa [Real.sqrt_zero]
  filter_upwards [u.read_error r p q lt,
    ((square_converges r p q lt).sqrt.eventually (gt_mem_nhds l))] with i h h'
  intro f j
  exact (h f j).trans (mul_le_mul_of_nonneg_left (le_of_lt h') (by positivity))

theorem Represents.read_converges (p q : ℕ) (lt : θ < 1) (f j : Lp ℂ 2 clock) :
    Tendsto (fun i => reading (slots N b k C p q i) f j) atTop
      (𝓝 ⟪u.source r.integrable q f,u.source r.integrable p j⟫_ℂ) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((u.read_error r p q lt).mono (fun _ a => a f j)) ?_
  simpa using (square_converges r p q lt).sqrt.const_mul (‖f‖ * ‖j‖)

#print axioms Represents.read_error
#print axioms Represents.read_uniform
#print axioms Represents.read_converges
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
