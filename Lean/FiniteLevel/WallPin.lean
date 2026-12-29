import WallInner
/-!
# Pinning a single spatial field and keeping every fermionic index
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
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsFiniteMeasure μ]

namespace Kernel
variable (K L R : Kernel X J)

def pin (x : X) : Kernel X J where
  run y z := K.run y x * (K.run z x)ᴴ
  cont := (K.smooth continuous_fst continuous_const).matrix_mul
    (K.smooth continuous_snd continuous_const).matrix_conjTranspose

theorem pin_bound (x : X) : (K.pin x).mass μ ≤ (K.diagonal μ x)^2 := by
  let f := fun z => size (K.run z x)
  have c : Continuous f := size_cont.comp (K.smooth continuous_id continuous_const)
  have h (z : X) : (K.pin x).diagonal μ z ≤ K.diagonal μ x * f z := by
    unfold diagonal
    rw [← integral_mul_const]
    refine integral_mono (continuous_int (size_cont.comp
      ((K.pin x).smooth continuous_id continuous_const)))
      (continuous_int (c.mul continuous_const)) (fun y => ?_)
    exact (size_mul _ _).trans_eq (by rw [size_adj])
  rw [sq]
  conv_rhs => rhs; unfold diagonal
  rw [← integral_const_mul]
  refine integral_mono ?_ (continuous_int (continuous_const.mul c)) h
  exact continuous_int (K.pin x).diag_cont

lemma dot_point (A B C : Mat J) :
    dot (A * Bᴴ) C = (trace (Aᴴ * C * B)).re := by
  rw [dot,conjTranspose_mul,conjTranspose_conjTranspose,trace_mul_cycle Aᴴ C B]

lemma adj_left (x z : X) :
    ((K.adj.join L μ).run x z) = ∫ y, (K.run y x)ᴴ * L.run y z ∂μ := rfl

lemma contract_pin (x z : X) :
    (∫ y, dot ((K.pin x).run y z) (L.run y z) ∂μ) =
      (trace ((K.adj.join L μ).run x z * K.run z x)).re := by
  have c : Continuous (fun y => K.adj.run x y * L.run y z * K.run z x) := by fun_prop
  have i := c.integrable_of_hasCompactSupport (μ:=μ) (.of_compactSpace _)
  rw [join_eq,pull_right (K.adj.entry_int L x z),mean_trace i]
  refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm
    (c.matrix_trace.integrable_of_hasCompactSupport (.of_compactSpace _)))
  exact integral_congr_ae (Eventually.of_forall fun _ => dot_point _ _ _)

theorem pin_trace (x : X) :
    (K.pin x).pairing L μ = (trace (((K.adj.join L μ).join K μ).run x x)).re := by
  let U := K.adj.join L μ
  have c : Continuous (fun z => U.run x z * K.run z x) := by fun_prop
  rw [join_eq,mean_trace (U.entry_int K x x)]
  simp_rw [pairing,contract_pin]
  exact Complex.reCLM.integral_comp_comm (c.matrix_trace.integrable_of_hasCompactSupport
    (.of_compactSpace _))

end Kernel

#print axioms Kernel.pin_bound
#print axioms Kernel.dot_point
#print axioms Kernel.adj_left
#print axioms Kernel.contract_pin
#print axioms Kernel.pin_trace

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
