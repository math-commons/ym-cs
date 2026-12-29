import WilsonSpacePacketUniform
/-!
# Hilbert–Schmidt bound from the integrated connected response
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

include u d

theorem Represents.adjoint_norm (p : ℕ) (x : E) :
    ‖ContinuousLinearMap.adjoint (u.source d p) x‖ ^ 2 =
      ∫ t, ‖⟪x,packet φ p t⟫_ℂ‖ ^ 2 ∂clock := by
  have a := L2_square (Lp.memLp (ContinuousLinearMap.adjoint (u.source d p) x))
  rw [Lp.norm_toLp] at a
  refine a.trans (integral_congr_ae ?_)
  filter_upwards [u.adjoint_source d p x] with t ht
  rw [ht,norm_inner_symm]

theorem Represents.bessel {ι : Type} {v : ι → E} (p : ℕ) (e : Orthonormal ℂ v)
    (s : Finset ι) :
    ∑ i ∈ s, ‖ContinuousLinearMap.adjoint (u.source d p) (v i)‖ ^ 2 ≤
      ∫ t, (W p p t).re - 1 ∂clock := by
  have a := u.packet_L2 d p
  have z : ∀ i, Integrable (fun t => ‖⟪v i,packet φ p t⟫_ℂ‖ ^ 2) clock :=
    fun i => (memLp_two_iff_integrable_sq_norm ((a.const_inner (v i) (𝕜:=ℂ)).1)).mp
      (a.const_inner (v i))
  simp_rw [u.adjoint_norm d]
  rw [← integral_finsetSum _ (fun i _ => z i)]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => z i))
    ((show Integrable _ clock from d p p).re.sub (integrable_const 1)) ?_
  filter_upwards [clock_ae] with t h
  rw [← u.packet_square h]
  exact e.sum_inner_products_le _

#print axioms Represents.adjoint_norm
#print axioms Represents.bessel
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
