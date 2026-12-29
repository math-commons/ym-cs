import JumpBlocks
/-!
# Finite random selection among different spatial and spin blocks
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

namespace Jump
namespace Exchange
variable {I : Type} [TopologicalSpace I] [DiscreteTopology I] (P : I → X × X → X × X)

def keep (z : (X × X) × I) := (P z.2 z.1,z.2)
def choose (z : X × X × I) := ((P z.2.2 (z.1,z.2.1)).1,(P z.2.2 (z.1,z.2.1)).2,z.2.2)

lemma keep_cont (p : ∀ i, Continuous (P i)) : Continuous (keep P) := by
  apply continuous_prod_of_discrete_right.mpr
  intro i
  exact (p i).prodMk continuous_const

lemma choose_cont (p : ∀ i, Continuous (P i)) : Continuous (choose P) := by
  have h := (keep_cont P p).comp ((continuous_fst.prodMk continuous_snd.fst).prodMk
    continuous_snd.snd)
  exact h.fst.fst.prodMk (h.fst.snd.prodMk h.snd)

omit [TopologicalSpace X] [TopologicalSpace I] [DiscreteTopology I] in
lemma choose_flip (p : ∀ i, Function.Involutive (P i)) : Function.Involutive (choose P) := by
  intro z
  simp only [choose,Prod.mk.eta,p _ _]

variable [Fintype I] [MeasurableSpace I] [BorelSpace I]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} {α : Measure I} [IsFiniteMeasure μ]

lemma keep_law (c : ∀ i, Continuous (P i))
    (p : ∀ i, MeasurePreserving (P i) (μ.prod μ) (μ.prod μ)) :
    MeasurePreserving (keep P) ((μ.prod μ).prod α) ((μ.prod μ).prod α) := by
  have t := (keep_cont P c).measurable
  refine ⟨t,Measure.ext fun s h => ?_⟩
  rw [Measure.map_apply t h,Measure.prod_apply_symm (t h),Measure.prod_apply_symm h]
  apply lintegral_congr
  intro i
  exact (p i).measure_preimage
    (h.preimage (measurable_id.prodMk (measurable_const (a:=i)))).nullMeasurableSet

lemma choose_law (c : ∀ i, Continuous (P i))
    (p : ∀ i, MeasurePreserving (P i) (μ.prod μ) (μ.prod μ)) :
    MeasurePreserving (choose P) (μ.prod (μ.prod α)) (μ.prod (μ.prod α)) :=
  (measurePreserving_prodAssoc μ μ α).comp
    ((keep_law P c p).comp (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ μ α)))

end Exchange
end Jump

#print axioms Jump.Exchange.keep_cont
#print axioms Jump.Exchange.choose_cont
#print axioms Jump.Exchange.choose_flip
#print axioms Jump.Exchange.keep_law
#print axioms Jump.Exchange.choose_law

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
