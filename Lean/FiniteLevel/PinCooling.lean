import SectorRank
/-!
# Cauchy at a single column propagates a pinned lower bound through squaring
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

omit [T2Space X] [SecondCountableTopology X] in
lemma avg_cs {f g : X → Mat J} (a : Continuous f) (b : Continuous g) :
    (∫ y, dot (f y) (g y) ∂μ)^2 ≤ (∫ y, size (f y) ∂μ) * ∫ y, size (g y) ∂μ := by
  apply quadratic
  apply quadratic_average (size_cont.comp a) (dot_cont.comp (a.prodMk b)) (size_cont.comp b)
  intro y t
  exact (size_form (f y) (g y) t) ▸ size_nn ((t:ℂ) • f y + g y)

theorem column_cs (x : X) :
    (trace ((K.adj.join L μ).run x x)).re ^ 2 ≤ K.diagonal μ x * L.diagonal μ x := by
  have a : Continuous (fun y => K.run y x) := K.smooth continuous_id continuous_const
  have b : Continuous (fun y => L.run y x) := L.smooth continuous_id continuous_const
  have c : Continuous (fun y => trace (K.adj.run x y * L.run y x)) :=
    ((K.adj.smooth continuous_const continuous_id).matrix_mul b).matrix_trace
  rw [join_eq,mean_trace (K.adj.entry_int L x x),← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (c.integrable_of_hasCompactSupport (.of_compactSpace _))]
  change (∫ y, dot (K.run y x) (L.run y x) ∂μ)^2 ≤ K.diagonal μ x * L.diagonal μ x
  exact avg_cs (μ:=μ) a b

theorem pin_double (x : X) :
    ((K.pin x).pairing L μ)^2 ≤ K.diagonal μ x * (K.pin x).pairing (L.square μ) μ := by
  rw [pin_trace,associative,pin_trace,square]
  have e : (K.adj.join (L.adj.join L μ) μ).join K μ =
      (L.join K μ).adj.join (L.join K μ) μ := by
    simp only [adj_join,associative]
  rw [e,diag_trace,Complex.ofReal_re]
  exact K.column_cs _ x

end Kernel

#print axioms Kernel.avg_cs
#print axioms Kernel.column_cs
#print axioms Kernel.pin_double

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
