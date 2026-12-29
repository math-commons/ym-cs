import WilsonSpacePacketBound
/-!
# Euclidean smearing as a bounded operator on L²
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

def Represents.source (p : ℕ) : Lp ℂ 2 clock →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => smear φ p f
      map_add' := by
        intro f g
        rw [smear,smear,smear,← integral_add (u.weighted d p (Lp.memLp f))
          (u.weighted d p (Lp.memLp g))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with t ht
        rw [ht,Pi.add_apply,add_smul]
      map_smul' := by
        intro a f
        simp only [smear,RingHom.id_apply,← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul a f] with t ht
        rw [ht,Pi.smul_apply,smul_assoc] }
    ‖(u.packet_L2 d p).toLp _‖ (fun f => by
      have t := u.smear_bound d p (Lp.memLp f)
      rw [Lp.norm_toLp _ (Lp.memLp f)] at t
      exact t)

theorem Represents.source_apply (p : ℕ) (hf : MemLp f 2 clock) :
    u.source d p (hf.toLp f) = smear φ p f := by
  change smear φ p (hf.toLp f) = _
  simp only [smear]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h => by dsimp only; rw [h])

#print axioms Represents.source
#print axioms Represents.source_apply
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
