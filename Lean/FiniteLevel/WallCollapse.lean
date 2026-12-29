import WallClose
/-!
# Contract one more site and its incoming gauge transport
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
variable [Group X] [Group G]

variable (K : Kernel X J)

def lastTrace (z : (Patch X G n × Patch X G 0) × G) :=
  trace (K.run (fst z.1.1) (fst z.1.2) *
    A.run (fst z.1.2) (lst z.1.1) z.2 * A.path z.1.1)

lemma lastTrace_cont : Continuous (A.lastTrace (n:=n) K) := by
  unfold lastTrace fst lst
  exact (((K.smooth ((continuous_apply _).comp continuous_fst.fst.fst)
    ((continuous_apply _).comp continuous_fst.snd.fst)).matrix_mul
      (A.smooth ((continuous_apply _).comp continuous_fst.snd.fst)
        ((continuous_apply _).comp continuous_fst.fst.fst) continuous_snd)).matrix_mul
          (A.path_cont.comp continuous_fst.fst)).matrix_trace

lemma lastTrace_eq (a : Patch X G (n+1)) :
    A.joinTrace K a = A.lastTrace K (Torus.Bridge.Strip.separate (m:=n) (n:=0) rfl a) := by
  rw [joinTrace,at_end,← Matrix.mul_assoc]
  rfl

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace G] [CompactSpace G] [BorelSpace G] [SecondCountableTopology G]
  {ν : Measure G} [IsProbabilityMeasure ν]

theorem lastTrace_mean (a : Patch X G n) (b : Patch X G 0) :
    (∫ v, A.lastTrace K ((a,b),v) ∂ν) =
      trace (K.run (fst a) (fst b) * (A.mean ν).run (fst b) (lst a) * A.path a) := by
  have c : Continuous (fun v =>
      K.run (fst a) (fst b) * A.run (fst b) (lst a) v * A.path a) :=
    (continuous_const.matrix_mul (A.smooth continuous_const continuous_const
      continuous_id)).matrix_mul continuous_const
  unfold lastTrace
  dsimp only
  rw [← mean_trace (c.integrable_of_hasCompactSupport (.of_compactSpace _)),
    mean_sandwich (A.step_int _ _)]
  rfl

variable [MeasurableSpace X] [BorelSpace X] [IsTopologicalGroup X] [IsTopologicalGroup G]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

theorem last_site (a : Patch X G n) :
    (∫ b, ∫ v, A.lastTrace K ((a,b),v) ∂ν ∂base μ ν 0) =
      A.joinTrace (K.join (A.mean ν) μ) a := by
  let f := fun x => K.run (fst a) x * (A.mean ν).run x (lst a)
  have c : Continuous (fun x => f x * A.path a) :=
    ((K.smooth continuous_const continuous_id).matrix_mul
      ((A.mean ν).smooth continuous_id continuous_const)).matrix_mul continuous_const
  simp_rw [lastTrace_mean]
  rw [Momentum.rearranged (single_law (ν:=ν)) (c.matrix_trace.integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  exact tr_mul (K.entry_int _ _ _) _ (c.integrable_of_hasCompactSupport (.of_compactSpace _))

end Step

#print axioms Step.lastTrace_cont
#print axioms Step.lastTrace_eq
#print axioms Step.lastTrace_mean
#print axioms Step.last_site

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
