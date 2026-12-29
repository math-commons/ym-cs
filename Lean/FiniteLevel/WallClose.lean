import WallPath
/-!
# Integrate the closing link before contracting the time strip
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

def joinTrace (K : Kernel X J) (a : Patch X G n) :=
  trace (K.run (fst a) (lst a) * A.path a)

omit [DecidableEq J] in
lemma tr_mul {H : Type} [MeasurableSpace H] {ξ : Measure H}
    {F : H → Mat J} (h : Integrable F ξ) (B : Mat J)
    (p : Integrable (fun v => F v * B) ξ) :
    (∫ v, trace (F v * B) ∂ξ) = trace ((∫ v, F v ∂ξ) * B) := by
  rw [Kernel.pull_right h,mean_trace p]

omit [IsTopologicalGroup X] [IsTopologicalGroup G] [BorelSpace X]
    [SecondCountableTopology G] [SecondCountableTopology X] [CompactSpace X] [CompactSpace G]
    [T2Space X] [BorelSpace G] [MeasurableSpace X] [MeasurableSpace G] in
lemma joinTrace_cont (K : Kernel X J) :
    Continuous (A.joinTrace (n:=n) K) :=
  ((K.smooth ((continuous_apply _).comp continuous_fst)
    ((continuous_apply _).comp continuous_fst)).matrix_mul A.path_cont).matrix_trace

omit [MeasurableSpace X] [BorelSpace X] [IsTopologicalGroup X] [IsTopologicalGroup G] in
lemma closing_mean (a : Patch X G n) :
    (∫ v, trace (A.run (fst a) (lst a) v * A.path a) ∂ν) =
      A.joinTrace (A.mean ν) a := by
  exact tr_mul (A.step_int _ _) _ (((A.smooth continuous_const continuous_const
    continuous_id).matrix_mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem circuit_mean (n : ℕ) :
    (∫ a, A.circuit a ∂periodic μ ν n) =
      ∫ a, A.joinTrace (A.mean ν) a ∂base μ ν n := by
  let f := fun z : Patch X G n × G =>
    trace (A.run (fst z.1) (lst z.1) z.2 * A.path z.1)
  have c : Continuous f := by
    unfold f fst lst
    exact ((A.smooth ((continuous_apply _).comp continuous_fst.fst)
      ((continuous_apply _).comp continuous_fst.fst) continuous_snd).matrix_mul
        (A.path_cont.comp continuous_fst)).matrix_trace
  rw [scatter (f:=A.circuit) cycle_law
    (c.integrable_of_hasCompactSupport (.of_compactSpace _)) A.opening]
  exact integral_congr_ae (Eventually.of_forall A.closing_mean)

end Step

#print axioms Step.tr_mul
#print axioms Step.joinTrace_cont
#print axioms Step.closing_mean
#print axioms Step.circuit_mean

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
