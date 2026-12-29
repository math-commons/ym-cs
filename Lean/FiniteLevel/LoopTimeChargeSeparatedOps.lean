import LoopTimeChargeSeparated
/-!
# Powers, finite products and substitutions in the separated calculus
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {X : Type} [TopologicalSpace X]
namespace Separated
variable {F : ℂ → X → ℂ}

lemma pow (a : Separated F) (n : ℕ) : Separated (fun z x => F z x ^ n) := by
  induction n with
  | zero => simp only [pow_zero];exact const continuous_const
  | succ n ih => simp only [pow_succ];exact ih.mul a

lemma prod {ι : Type} [Fintype ι] {B : ι → ℂ → X → ℂ} (a : ∀ i, Separated (B i)) :
    Separated (fun z x => ∏ i, B i z x) := by
  suffices ∀ s : Finset ι, Separated (fun z x => ∏ i ∈ s, B i z x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty];exact const continuous_const
  | @insert i s h ih => simp only [prod_insert h]; exact (a _).mul ih

lemma pull {Y : Type} [TopologicalSpace Y] (a : Separated F) {g : Y → X} (c : Continuous g) :
    Separated (fun z y => F z (g y)) := by
  obtain ⟨I,i,u,v,t,h,e⟩ := a
  exact ⟨I,i,u,fun j y => v j (g y),t,fun j => (h _).comp c,fun z y => e z (g y)⟩

lemma cont (a : Separated F) (z : ℂ) : Continuous (F z) := by
  obtain ⟨I,i,u,v,t,h,e⟩ := a
  rw [funext (e z)]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (h _)
end Separated

end Charge

#print axioms Charge.Separated.pow
#print axioms Charge.Separated.prod
#print axioms Charge.Separated.pull
#print axioms Charge.Separated.cont

end YMCS.Torus.WilsonLoop.Time
