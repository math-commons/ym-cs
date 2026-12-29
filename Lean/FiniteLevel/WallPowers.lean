import WallKernel
/-!
# Composition, reflection and positive integral powers without a spectral assumption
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

lemma pull_right {H : Type} [MeasurableSpace H] {ξ : Measure H} {F : H → Mat J}
    (h : Integrable F ξ) (A : Mat J) :
    (∫ z, F z ∂ξ) * A = ∫ z, F z * A ∂ξ := by
  simpa only [Matrix.one_mul] using (mean_sandwich h (1 : Mat J) A).symm

lemma pull_left {H : Type} [MeasurableSpace H] {ξ : Measure H} {F : H → Mat J}
    (h : Integrable F ξ) (A : Mat J) :
    A * (∫ z, F z ∂ξ) = ∫ z, A * F z ∂ξ := by
  simpa only [Matrix.mul_one] using (mean_sandwich h A (1 : Mat J)).symm

theorem associative : (K.join L μ).join R μ = K.join (L.join R μ) μ := by
  ext x y : 1
  simp_rw [join_eq,pull_right (K.entry_int L _ _),pull_left (L.entry_int R _ _),Matrix.mul_assoc]
  have c : Continuous (fun z : X × X =>
      K.run x z.2 * (L.run z.2 z.1 * R.run z.1 y)) := by fun_prop
  exact integral_integral_swap (c.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- Index n means n+1 time steps. -/
def iterate (μ : Measure X) [IsFiniteMeasure μ] : ℕ → Kernel X J
  | 0 => K
  | n+1 => (iterate μ n).join K μ

lemma split (m n : ℕ) :
    K.iterate μ (m+n+1) = (K.iterate μ m).join (K.iterate μ n) μ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (K.iterate μ (m+n+1)).join K μ = (K.iterate μ m).join ((K.iterate μ n).join K μ) μ
    rw [ih,associative]

lemma iterate_symm (h : K.adj = K) (n : ℕ) : (K.iterate μ n).adj = K.iterate μ n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate,adj_join,ih,h]
    simpa only [Nat.zero_add,iterate] using (K.split (μ:=μ) 0 n).symm

def loop (K : Kernel X J) (μ : Measure X) := ∫ x, trace (K.run x x) ∂μ

theorem doubled (h : K.adj = K) (n : ℕ) :
    (K.iterate μ (n+n+1)).loop μ =
      ∫ x, ∫ y, trace (((K.iterate μ n).run y x)ᴴ * (K.iterate μ n).run y x) ∂μ ∂μ := by
  rw [K.split]
  let U := K.iterate μ n
  have a : U.adj = U := K.iterate_symm h n
  change ∫ x, trace ((U.join U μ).run x x) ∂μ = _
  conv_lhs => enter [2,x]; rw [join_eq,mean_trace (U.entry_int U x x)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change trace (U.run x y * U.run y x) = trace (U.adj.run x y * U.run y x)
  rw [a]

end Kernel

#print axioms Kernel.pull_left
#print axioms Kernel.pull_right
#print axioms Kernel.associative
#print axioms Kernel.split
#print axioms Kernel.iterate_symm
#print axioms Kernel.doubled

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
