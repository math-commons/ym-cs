import WilsonSpacePacketOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint
/-!
# The adjoint records the actual interior probes almost everywhere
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

theorem Represents.adjoint_source (p : ℕ) (x : E) :
    ContinuousLinearMap.adjoint (u.source d p) x =ᵐ[clock] fun t => ⟪packet φ p t,x⟫_ℂ := by
  have a : MemLp (fun t => ⟪packet φ p t,x⟫_ℂ) 2 clock := (u.packet_L2 d p).inner_const x
  suffices y : ContinuousLinearMap.adjoint (u.source d p) x = a.toLp _ by
    rw [y]
    exact a.coeFn_toLp
  apply ext_inner_right ℂ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def]
  change ⟪x,smear φ p h⟫_ℂ = _
  rw [u.pair_smear d _ p (Lp.memLp h)]
  refine integral_congr_ae ?_
  filter_upwards [a.coeFn_toLp] with t ht
  rw [RCLike.inner_apply,ht,inner_conj_symm]

theorem Represents.adjoint_zero {p : ℕ} {x : E}
    (h : ContinuousLinearMap.adjoint (u.source d p) x = 0)
    (b : t ∈ Set.Ioo (0:ℝ) 1) : ⟪x,packet φ p t⟫_ℂ = 0 := by
  have e := u.adjoint_source d p x
  rw [h] at e
  have y : ⟪packet φ p t,x⟫_ℂ = 0 :=
    Measure.eqOn_Ioo_of_ae_eq (μ:=volume) (e.symm.trans (Lp.coeFn_zero ℂ 2 clock))
      ((u.packet_cont p).inner continuousOn_const) continuousOn_const b
  rw [← inner_conj_symm,y,map_zero]

#print axioms Represents.adjoint_source
#print axioms Represents.adjoint_zero
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
