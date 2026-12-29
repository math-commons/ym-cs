import BathMass
/-!
# A heat-bath update on any finite family of independent replacement blocks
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
variable {I : Type}
namespace Blocks
variable (B : Blocks I X)
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
  {w : X → ℝ}
variable [TopologicalSpace I] [DiscreteTopology I]
lemma rate_cont (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ) :
    Continuous (B.conductance ν w) := by
  have u : Continuous (fun a : (X × X) × I => B.normAt ν w a.2 a.1.1) :=
    continuous_prod_of_discrete_right.mpr (fun i => (B.norm_cont cw i).comp continuous_fst)
  exact ((cw.comp continuous_fst).mul (cw.comp (choose_cont _ B.cont).fst)).div
    (u.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd))
    (fun _ => (B.norm_pos cw p z _ _).ne')

def bath (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ) : Update X (X × I) where
  swap := choose B.move
  smooth := choose_cont _ B.cont
  flip := choose_flip _ B.flip
  rate := B.conductance ν w
  cont := B.rate_cont cw p z
  nn := fun _ => div_nonneg (mul_nonneg (p _).le (p _).le) (B.norm_pos cw p z _ _).le
  same := B.symmetric

variable [Fintype I] [MeasurableSpace I] [BorelSpace I]
variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)

theorem bath_law (a : ∀ i, MeasurePreserving (B.move i) (ν.prod ν) (ν.prod ν)) :
    MeasurePreserving (B.bath cw p z).swap (ν.prod (ν.prod (Measure.count (α:=I))))
      (ν.prod (ν.prod (Measure.count (α:=I)))) :=
  choose_law _ B.cont a

def conditionalMean (ν : Measure X) (w : X → ℝ) (g : X → ℂ) (i : I) (x : X) :=
  (∫ y, (w (B.move i (x,y)).1 : ℂ) * g (B.move i (x,y)).1 ∂ν) / B.normAt ν w i x

omit [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  [IsFiniteMeasure ν] [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I] in
lemma mean_same (g : X → ℂ) (i : I) (x y : X) :
    B.conditionalMean ν w g i (B.move i (x,y)).1 = B.conditionalMean ν w g i x := by
  simp only [conditionalMean,B.again,B.norm_same]

end Blocks
end Exchange
end Jump

#print axioms Jump.Exchange.Blocks.rate_cont
#print axioms Jump.Exchange.Blocks.bath_law
#print axioms Jump.Exchange.Blocks.mean_same

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
