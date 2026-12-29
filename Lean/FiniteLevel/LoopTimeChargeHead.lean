import LoopTimeChargeSeam
import Mathlib.MeasureTheory.Integral.Pi
/-!
# Removing the first independent row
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

abbrev iid {Y : Type} [MeasurableSpace Y] (m : Measure Y) (r : ℕ) :=
  Measure.pi (fun _ : Fin r => m)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma cons_cont : Continuous (fun z : X × (Fin n → X) =>
    (Fin.cons z.1 z.2 : Fin (n+1) → X)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => simpa using (continuous_fst (X:=X) (Y:=Fin n → X))
  | succ i => simp; fun_prop

lemma head {B : (Fin (n+1) → X) → E} (u : Continuous B) :
    (∫ x, B x ∂(iid μ (n+1))) = ∫ a, ∫ b, B (Fin.cons a b) ∂(iid μ n) ∂μ := by
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm).integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.insertNth_zero,Fin.zero_succAbove,cast_eq]
  exact integral_prod _ ((u.comp cons_cont).integrable_of_hasCompactSupport (.of_compactSpace _))

end Charge

#print axioms Charge.cons_cont
#print axioms Charge.head

end YMCS.Torus.WilsonLoop.Time
