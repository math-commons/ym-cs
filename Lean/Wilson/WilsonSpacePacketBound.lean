import WilsonSpacePacketPair
/-!
# An exact operator bound from the connected diagonal susceptibility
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

include u d

theorem Represents.smear_bound (p : ℕ) (hf : MemLp f 2 clock) :
    ‖smear φ p f‖ ≤ ‖(u.packet_L2 d p).toLp _‖ * ‖hf.toLp _‖ := by
  have a := u.packet_L2 d p
  have b := norm_inner_le_norm (𝕜:=ℝ) (a.norm.toLp _) (hf.norm.toLp _)
  rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm,eLpNorm_norm,
    Real.norm_eq_abs,L2.inner_def] at b
  rw [Lp.norm_toLp,Lp.norm_toLp]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans b)
  refine integral_congr_ae ?_
  filter_upwards [a.norm.coeFn_toLp,hf.norm.coeFn_toLp] with t ht ht'
  rw [RCLike.inner_apply,ht,ht',norm_smul]
  simp

#print axioms Represents.smear_bound
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
