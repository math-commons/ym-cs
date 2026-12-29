import LoopTimeChargeRead
/-!
# Removing the final independent Haar coordinate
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

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma snoc_cont : Continuous (fun z : X × (Fin n → X) =>
    (Fin.snoc z.2 z.1 : Fin (n+1) → X)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.lastCases with
  | last => simp; fun_prop
  | cast i => simp; fun_prop

lemma rear {B : (Fin (n+1) → X) → E} (u : Continuous B) :
    (∫ x, B x ∂(iid μ (n+1))) = ∫ a, ∫ b, B (Fin.snoc b a) ∂(iid μ n) ∂μ := by
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)).symm).integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.insertNth_last']
  exact integral_prod _ ((u.comp snoc_cont).integrable_of_hasCompactSupport (.of_compactSpace _))

end Charge

#print axioms Charge.snoc_cont
#print axioms Charge.rear

end YMCS.Torus.WilsonLoop.Time
