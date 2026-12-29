import WallPowers
/-!
# A time step with Haar gauge transport and adjoint reversal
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

structure Step (X G J : Type) [TopologicalSpace X] [TopologicalSpace G] where
  run : X → X → G → Mat J
  cont : Continuous (fun s : X × X × G => run s.1 s.2.1 s.2.2)

namespace Step
variable (A : Step X G J)

omit [Fintype J] in
@[fun_prop] lemma smooth {Y : Type} [TopologicalSpace Y] {x y : Y → X} {v : Y → G}
    (p : Continuous x) (q : Continuous y) (r : Continuous v) :
    Continuous fun z => A.run (x z) (y z) (v z) := A.cont.comp (p.prodMk (q.prodMk r))

variable [MeasurableSpace G] [CompactSpace G] [BorelSpace G] [SecondCountableTopology G]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X]

def mean (ν : Measure G) [IsFiniteMeasure ν] : Kernel X J where
  run x y := ∫ v, A.run x y v ∂ν
  cont := by
    apply integrate_cont
    exact A.smooth continuous_fst.fst continuous_fst.snd continuous_snd

variable {ν : Measure G} [IsFiniteMeasure ν]

omit [SecondCountableTopology G] [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
lemma step_int (x y : X) : Integrable (A.run x y) ν :=
  (A.smooth continuous_const continuous_const continuous_id).integrable_of_hasCompactSupport
    (.of_compactSpace _)

lemma mean_symm [Group G] [MeasurableInv G] [ν.IsInvInvariant]
    (h : ∀ y x v, (A.run y x v)ᴴ = A.run x y v⁻¹) :
    (A.mean ν).adj = A.mean ν := by
  ext x y : 1
  change (∫ v, A.run y x v ∂ν)ᴴ = ∫ v, A.run x y v ∂ν
  have k : Integrable (fun v => (A.run y x v)ᴴ) ν :=
    (A.smooth continuous_const continuous_const continuous_id).matrix_conjTranspose.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← mean_adj (A.step_int y x) k]
  simp_rw [h]
  exact integral_inv_eq_self _ _

end Step

#print axioms Step.smooth
#print axioms Step.step_int
#print axioms Step.mean_symm

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
