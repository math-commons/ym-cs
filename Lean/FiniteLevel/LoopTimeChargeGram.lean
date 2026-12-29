import LoopTimeChargePositive
/-!
# Double gauge averages of positive-type insertions
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsProbabilityMeasure ν] {f : G → ℂ} {V : G → Matrix I J ℂ}

lemma gram (v : Continuous V) (p : PositiveType f) :
    (∫ h, ∫ k, f (k*h⁻¹) • (V h * (V k)ᴴ) ∂ν ∂ν).PosSemidef := by
  let B (h k : G) := f (k*h⁻¹) • (V h * (V k)ᴴ)
  have c : Continuous B.uncurry := by
    have u := p.cont
    unfold Function.uncurry B
    fun_prop
  have d (h : G) : Continuous (B h) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨R,l,u,t,y⟩ := p
  let w (i : I) (s : R × J) (h : G) := u s.1 h * conj (V h i s.2)
  have a (i : I) (s : R × J) : Continuous (w i s) := by
    unfold w
    apply (t _).mul
    fun_prop
  let W : Matrix I (R × J) ℂ := fun i s => conj (∫ h, w i s h ∂ν)
  suffices (∫ h, ∫ k, B h k ∂ν ∂ν) = W * Wᴴ by
    rw [show (∫ h, ∫ k, f (k*h⁻¹) • (V h * (V k)ᴴ) ∂ν ∂ν) = W * Wᴴ from this]
    exact posSemidef_self_mul_conjTranspose W
  ext i j
  rw [Strip.mean_entry (intm _ (smooth ν c)),Matrix.mul_apply]
  simp only [W,conjTranspose_apply,Complex.star_def,starRingEnd_self_apply]
  rw [Bridge.gram_integral ν (a i) (a j)]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  dsimp only
  rw [Strip.mean_entry (intm ν (d h))]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [B,Matrix.smul_apply,smul_eq_mul,y,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def,Fintype.sum_prod_type,sum_mul,w,map_mul,starRingEnd_self_apply]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  ring

end Charge

#print axioms Charge.gram

end YMCS.Torus.WilsonLoop.Time
