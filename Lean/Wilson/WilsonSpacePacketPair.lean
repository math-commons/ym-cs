import WilsonSpacePacketInt
/-!
# Gram formula for arbitrary thermal time weights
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

theorem Represents.pair_smear (x : E) (p : ℕ) (hf : MemLp f 2 clock) :
    ⟪x,smear φ p f⟫_ℂ = ∫ t, f t * ⟪x,packet φ p t⟫_ℂ ∂clock := by
  rw [smear,← integral_inner (u.weighted d p hf)]
  simp_rw [inner_smul_right]

theorem Represents.smear_pair (p q : ℕ) (hf : MemLp f 2 clock) (hj : MemLp j 2 clock) :
    ⟪smear φ p f,smear φ q j⟫_ℂ =
      ∫ s, ∫ t, conj (f s) * j t * (W q p ((s+t)/2) - 1) ∂clock ∂clock := by
  rw [← inner_conj_symm,u.pair_smear d _ p hf,← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [clock_ae] with s hs
  rw [map_mul,inner_conj_symm,u.pair_smear d _ q hj,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [clock_ae] with t ht
  rw [u.packet_pair hs ht,mul_assoc]

#print axioms Represents.pair_smear
#print axioms Represents.smear_pair
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
