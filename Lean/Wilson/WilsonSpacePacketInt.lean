import WilsonSpacePacketStates
/-!
# The Euclidean packets accept arbitrary square-integrable time weights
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

lemma clock_ae : ∀ᵐ t ∂clock, t ∈ Set.Ioo (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

def smear (φ : Point → E) (p : ℕ) (f : ℝ → ℂ) :=
  ∫ t, f t • packet φ p t ∂clock

include u d

theorem Represents.packet_L2 (p : ℕ) : MemLp (packet φ p) 2 clock := by
  have a : AEStronglyMeasurable (packet φ p) clock :=
    (u.packet_cont p).aestronglyMeasurable measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq_norm a]
  refine ((show Integrable _ clock from d p p).re.sub (integrable_const 1)).congr ?_
  filter_upwards [clock_ae] with t ht
  exact (u.packet_square (p:=p) ht).symm

theorem Represents.weighted (p : ℕ) (hf : MemLp f 2 clock) :
    Integrable (fun t => f t • packet φ p t) clock :=
  memLp_one_iff_integrable.mp ((u.packet_L2 d p).smul hf)

#print axioms clock_ae
#print axioms Represents.packet_L2
#print axioms Represents.weighted
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
