import CurlWhite
/-!
# Fourth moments as actual integrals for two orthogonal transverse blocks
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def bil (x y z : E) := ⟪x,z⟫ * ⟪y,z⟫
def quad (x y u v z : E) := bil x y z * bil u v z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma split_quad (x y u v : E) :
    quad x y u v = (bil x u) * (bil y v) := by
  ext z
  simp only [quad,bil,Pi.mul_apply]
  ring

structure Ortho (x y u v : E) : Prop where
  first : ⟪x,y⟫ = 0
  next : ⟪x,v⟫ = 0
  last : ⟪u,y⟫ = 0
  both : ⟪u,v⟫ = 0

variable {x y u v : E}

lemma Ortho.indep (h : Ortho x y u v) :
    IndepFun (bil x u) (bil y v) (stdGaussian E) := by
  let A : Fin 2 → E := ![x,u]
  let B : Fin 2 → E := ![y,v]
  have e : ∀ i j, ⟪A i,B j⟫ = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact h.first
      | exact h.next
      | exact h.last
      | exact h.both
  let f := fun z : Fin 2 → ℝ => z 0 * z 1
  have m : Measurable f := by unfold f; fun_prop
  exact (gaussian_orthogonal e).comp m m

lemma Ortho.integrable (h : Ortho x y u v) : Integrable (quad x y u v) (stdGaussian E) := by
  rw [split_quad]
  exact h.indep.integrable_mul (gaussian_integrable x u) (gaussian_integrable y v)

theorem Ortho.factor (h : Ortho x y u v) :
    ∫ z, quad x y u v z ∂stdGaussian E = ⟪x,u⟫ * ⟪y,v⟫ := by
  rw [split_quad]
  exact (h.indep.integral_fun_mul_eq_mul_integral
    (gaussian_integrable x u).aestronglyMeasurable
    (gaussian_integrable y v).aestronglyMeasurable).trans
    (congrArg₂ (· * ·) (gaussian_inner x u) (gaussian_inner y v))

#print axioms Ortho.indep
#print axioms Ortho.integrable
#print axioms Ortho.factor

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
