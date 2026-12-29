import WallCollapse
/-!
# The exact gauge averaged kernel computes every periodic trace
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

namespace Step
variable (A : Step X G J) {n : ℕ}

variable [DecidableEq J]
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  [Group X] [IsTopologicalGroup X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
variable [Group G] [MeasurableSpace G] [CompactSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

variable (K : Kernel X J)

lemma shorten (n : ℕ) :
    (∫ a, A.joinTrace K a ∂base μ ν (n+1)) =
      ∫ a, A.joinTrace (K.join (A.mean ν) μ) a ∂base μ ν n := by
  have h := (A.lastTrace_cont K (n:=n)).integrable_of_hasCompactSupport
    (μ:=((base μ ν n).prod (base μ ν 0)).prod ν) (.of_compactSpace _)
  rw [scatter (f:=A.joinTrace K) (sew_law (m:=n) (n:=0) rfl) h (A.lastTrace_eq K),
    integral_prod _ h.integral_prod_left]
  exact integral_congr_ae (Eventually.of_forall (A.last_site K))

omit [T2Space X] in
lemma length_zero :
    (∫ a, A.joinTrace K a ∂base μ ν 0) = K.loop μ := by
  have c : Continuous (fun x => trace (K.run x x)) := (K.smooth continuous_id continuous_id).matrix_trace
  rw [Kernel.loop,← Momentum.rearranged (single_law (ν:=ν))
    (c.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change trace (K.run (fst a) (fst a) * 1) = _
  rw [Matrix.mul_one]

theorem fold (m n : ℕ) :
    (∫ a, A.joinTrace ((A.mean ν).iterate μ m) a ∂base μ ν n) =
      ((A.mean ν).iterate μ (m+n)).loop μ := by
  induction n generalizing m with
  | zero => exact A.length_zero _
  | succ n ih =>
    rw [shorten,show m + (n+1) = (m+1)+n by omega]
    exact ih (m+1)

theorem sewing (n : ℕ) :
    (∫ a, A.circuit a ∂periodic μ ν n) = ((A.mean ν).iterate μ n).loop μ := by
  rw [circuit_mean]
  simpa only [Nat.zero_add,Kernel.iterate] using (A.fold (ν:=ν) (μ:=μ) 0 n)

end Step

#print axioms Step.shorten
#print axioms Step.length_zero
#print axioms Step.fold
#print axioms Step.sewing

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
