import LoopTimeChargeJetMean
/-!
# Real trigonometric variation of a finite unitary rotation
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

variable {X : Type} [TopologicalSpace X] {F G : ℝ → X → ℂ} {f g : X → ℂ}

lemma Jet.cosine : Jet (fun t (_:X) => (Real.cos t:ℂ)) (fun _ => 0) := by
  refine ⟨Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst),
    fun t _ => ((-Real.sin t:ℝ):ℂ),?_,fun s _ => (Real.hasDerivAt_cos s).ofReal_comp,?_⟩
  · unfold Function.uncurry
    fun_prop
  · simp

lemma Jet.sine : Jet (fun t (_:X) => (Real.sin t:ℂ)) (fun _ => 1) := by
  refine ⟨Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst),
    fun t _ => (Real.cos t:ℂ),?_,fun s _ => (Real.hasDerivAt_sin s).ofReal_comp,?_⟩
  · unfold Function.uncurry
    fun_prop
  · simp

end Charge

#print axioms Charge.Jet.cosine
#print axioms Charge.Jet.sine

end YMCS.Torus.WilsonLoop.Time
