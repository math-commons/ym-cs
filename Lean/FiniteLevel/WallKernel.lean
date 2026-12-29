import CapPairGap
/-!
# Continuous matrix kernels on one compact time slice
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

lemma integrate_cont {Y Z E : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [FirstCountableTopology Y] [LocallyCompactSpace Y] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [CompactSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : Measure Z} [IsFiniteMeasure ξ] {f : Y → Z → E}
    (h : Continuous (Function.uncurry f)) : Continuous fun y => ∫ z, f y z ∂ξ := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ:=ξ) h isCompact_univ

structure Kernel (X J : Type) [TopologicalSpace X] where
  run : X → X → Mat J
  cont : Continuous (Function.uncurry run)

namespace Kernel

omit [Fintype J] in
@[ext] lemma ext {K L : Kernel X J} (h : ∀ x y, K.run x y = L.run x y) : K = L := by
  cases K; cases L
  congr
  exact funext fun x => funext (h x)

variable (K L : Kernel X J)

omit [Fintype J] in
@[fun_prop] lemma smooth {Y : Type} [TopologicalSpace Y] {x y : Y → X}
    (a : Continuous x) (b : Continuous y) : Continuous fun t => K.run (x t) (y t) :=
  K.cont.comp (a.prodMk b)

variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsFiniteMeasure μ]

omit [T2Space X] [SecondCountableTopology X] in
lemma entry_int (x y : X) :
    Integrable (fun z => K.run x z * L.run z y) μ :=
  ((K.smooth continuous_const continuous_id).matrix_mul
    (L.smooth continuous_id continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)

def join (μ : Measure X) [IsFiniteMeasure μ] : Kernel X J where
  run x y := ∫ z, K.run x z * L.run z y ∂μ
  cont := by
    apply integrate_cont
    exact (K.smooth continuous_fst.fst continuous_snd).matrix_mul
      (L.smooth continuous_snd continuous_fst.snd)

lemma join_eq (x y : X) :
    (K.join L μ).run x y = ∫ z, K.run x z * L.run z y ∂μ := rfl

def adj : Kernel X J where
  run x y := (K.run y x)ᴴ
  cont := (K.smooth continuous_snd continuous_fst).matrix_conjTranspose

theorem adj_join : (K.join L μ).adj = L.adj.join K.adj μ := by
  ext x y : 1
  change (∫ z, K.run y z * L.run z x ∂μ)ᴴ = (∫ z, (L.run z x)ᴴ * (K.run y z)ᴴ ∂μ)
  rw [← mean_adj (K.entry_int L y x) (by simp only [conjTranspose_mul]; exact L.adj.entry_int K.adj x y)]
  simp only [conjTranspose_mul]

end Kernel

#print axioms integrate_cont
#print axioms Kernel.ext
#print axioms Kernel.entry_int
#print axioms Kernel.join_eq
#print axioms Kernel.adj_join

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
