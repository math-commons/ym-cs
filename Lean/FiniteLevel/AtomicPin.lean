import AtomicMass
/-!
# Each resolved column gives a rank-one contribution with known squared mass
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open scoped Matrix.Norms.Operator
attribute [local instance] mENorm
namespace Kernel
variable (K : Kernel X Unit)

def amplitude (y x : X) := K.run y x () ()

lemma unit_size (A : Mat Unit) : size A = ‖A () ()‖^2 := by
  simp [size_eq]

lemma amplitude_cont : Continuous (Function.uncurry K.amplitude) :=
  K.cont.matrix_elem () ()

lemma pin_entry (x y z : X) :
    (K.pin x).amplitude y z = K.amplitude y x * conj (K.amplitude z x) := by
  simp [amplitude,pin,Matrix.mul_apply]

lemma pin_size (x y z : X) :
    size ((K.pin x).run y z) = size (K.run y x) * size (K.run z x) := by
  simp only [unit_size]
  change ‖(K.pin x).amplitude y z‖^2 = ‖K.amplitude y x‖^2 * ‖K.amplitude z x‖^2
  rw [pin_entry,norm_mul,RCLike.norm_conj,mul_pow]

def ray (x : X) (v : X × X) := (K.pin x).amplitude v.2 v.1

lemma ray_cont : Continuous (Function.uncurry K.ray) := by
  change Continuous (fun p : X × X × X => (K.pin p.1).amplitude p.2.2 p.2.1)
  simp_rw [pin_entry]
  exact (K.amplitude_cont.comp (continuous_snd.snd.prodMk continuous_fst)).mul
    (continuous_star.comp (K.amplitude_cont.comp (continuous_snd.fst.prodMk continuous_fst)))

variable [MeasurableSpace X] {μ : Measure X}

theorem pin_mass (x : X) : (K.pin x).mass μ = (K.diagonal μ x)^2 := by
  simp only [mass,diagonal,pin_size,integral_mul_const,integral_const_mul,sq]

variable [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  [IsFiniteMeasure μ]

omit [T2Space X] in
theorem ray_size (x : X) :
    ∫ v, ‖K.ray x v‖^2 ∂μ.prod μ = (K.diagonal μ x)^2 := by
  rw [← K.pin_mass,mass_prod]
  simp only [unit_size,ray,amplitude]

theorem ray_mean (h : K.adj = K) (v : X × X) :
    ∫ x, K.ray x v ∂μ = (K.square μ).amplitude v.2 v.1 := by
  have e : K.square μ = K.join K.adj μ := by rw [square,h]
  rw [e,amplitude,join_eq,mean_entry (K.entry_int _ _ _)]
  rfl

end Kernel

#print axioms Kernel.unit_size
#print axioms Kernel.amplitude_cont
#print axioms Kernel.pin_entry
#print axioms Kernel.pin_size
#print axioms Kernel.pin_mass
#print axioms Kernel.ray_cont
#print axioms Kernel.ray_size
#print axioms Kernel.ray_mean

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
