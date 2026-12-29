import WallWilson
/-!
# Positive mass on the cut obtained by squaring an integrated half cylinder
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

def size (A : Mat J) := (trace (Aᴴ * A)).re

lemma trace_norm (A : Mat J) :
    trace (Aᴴ * A) = ↑(∑ j, ∑ i, ‖A i j‖^2) := by
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.ofReal_sum,Complex.ofReal_pow,Complex.conj_mul']

lemma size_eq (A : Mat J) : size A = ∑ j, ∑ i, ‖A i j‖^2 := by
  rw [size,trace_norm,Complex.ofReal_re]

lemma size_nn (A : Mat J) : 0 ≤ size A := by
  rw [size_eq]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

lemma size_cont : Continuous (size (J:=J)) :=
  Complex.continuous_re.comp (continuous_id.matrix_conjTranspose.matrix_mul
    continuous_id).matrix_trace

open scoped Matrix.Norms.Operator
attribute [local instance] mENorm
variable [MeasurableSpace X] {μ : Measure X}
namespace Kernel
variable (K : Kernel X J)

def diagonal (μ : Measure X) (x : X) := ∫ y, size (K.run y x) ∂μ
def mass (μ : Measure X) := ∫ x, K.diagonal μ x ∂μ

lemma diag_nn (x : X) : 0 ≤ K.diagonal μ x :=
  integral_nonneg fun _ => size_nn _

lemma mass_nn : 0 ≤ K.mass μ := integral_nonneg (K.diag_nn (μ:=μ))

variable [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ]

lemma diag_cont : Continuous (K.diagonal μ) :=
  integrate_cont (size_cont.comp (K.smooth continuous_snd continuous_fst))

lemma diag_trace (x : X) :
    ((K.adj.join K μ).run x x).trace = (K.diagonal μ x : ℂ) := by
  rw [join_eq,mean_trace (K.adj.entry_int K x x),diagonal,← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change trace ((K.run y x)ᴴ * K.run y x) = (size (K.run y x) : ℂ)
  rw [trace_norm,size_eq]

theorem mass_eq : (K.adj.join K μ).loop μ = (K.mass μ : ℂ) := by
  simp only [loop,diag_trace,mass,integral_complex_ofReal]

theorem even_mass (h : K.adj = K) (n : ℕ) :
    (K.iterate μ (n+n+1)).loop μ = ((K.iterate μ n).mass μ : ℂ) := by
  rw [K.split,← mass_eq,K.iterate_symm h]

end Kernel

#print axioms trace_norm
#print axioms size_eq
#print axioms size_nn
#print axioms size_cont
#print axioms Kernel.diag_nn
#print axioms Kernel.mass_nn
#print axioms Kernel.diag_cont
#print axioms Kernel.diag_trace
#print axioms Kernel.mass_eq
#print axioms Kernel.even_mass

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
