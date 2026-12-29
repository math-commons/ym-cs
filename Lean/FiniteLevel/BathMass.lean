import JumpWilson
/-!
# The positive conditional normalization is constant along each resampling block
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
structure Blocks (I X : Type) [TopologicalSpace X] where
  move : I → X × X → X × X
  cont : ∀ i, Continuous (move i)
  flip : ∀ i, Function.Involutive (move i)
  again : ∀ i x y z, (move i ((move i (x,y)).1,z)).1 = (move i (x,z)).1

namespace Blocks
variable (B : Blocks I X)
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
  {w : X → ℝ}

def normAt (ν : Measure X) (w : X → ℝ) (i : I) (x : X) :=
  ∫ y, w (B.move i (x,y)).1 ∂ν

omit [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  [IsFiniteMeasure ν] in
lemma norm_same (i : I) (x y : X) :
    B.normAt ν w i (B.move i (x,y)).1 = B.normAt ν w i x := by
  simp only [normAt,B.again]

lemma norm_cont (cw : Continuous w) (i : I) :
    Continuous (B.normAt ν w i) :=
  integrate_cont (cw.comp (B.cont i).fst)

omit [T2Space X] [SecondCountableTopology X] in
lemma norm_pos (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
    (i : I) (x : X) : 0 < B.normAt ν w i x := by
  have c : Continuous (fun y => w (B.move i (x,y)).1) :=
    cw.comp (((B.cont i).comp (continuous_const.prodMk continuous_id)).fst)
  rw [normAt,integral_pos_iff_support_of_nonneg (fun _ => (p _).le) (continuous_int c),
    Function.support_eq_univ (fun _ => (p _).ne')]
  exact z

def conductance (ν : Measure X) (w : X → ℝ) (z : X × X × I) :=
  w z.1 * w (B.move z.2.2 (z.1,z.2.1)).1 / B.normAt ν w z.2.2 z.1

omit [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  [IsFiniteMeasure ν] in
theorem symmetric (z : X × X × I) :
    B.conductance ν w (choose B.move z) = B.conductance ν w z := by
  rcases z with ⟨x,y,i⟩
  simp only [conductance,choose,Prod.mk.eta,B.flip _ _,B.norm_same]
  rw [mul_comm]

end Blocks
end Exchange
end Jump

#print axioms Jump.Exchange.Blocks.norm_same
#print axioms Jump.Exchange.Blocks.norm_cont
#print axioms Jump.Exchange.Blocks.norm_pos
#print axioms Jump.Exchange.Blocks.symmetric

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
