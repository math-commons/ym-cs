import LoopTimeChargeSlopeForm
/-!
# Finite products of insertions with entire scalar coefficients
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

lemma Separated.sum {Y : Type} [Fintype Y] {B : Y → ℂ → X → ℂ}
    (a : ∀ i, Separated (B i)) : Separated (fun z x => ∑ i, B i z x) := by
  suffices ∀ s : Finset Y, Separated (fun z x => ∑ i ∈ s, B i z x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact Separated.const continuous_const
  | @insert i s h ih => simp only [sum_insert h]; exact (a _).add ih

def Cells (T : ℂ → X → Mat I) := ∀ i j, Separated (fun z x => T z x i j)

namespace Cells
variable {T U : ℂ → X → Mat I}

omit [Fintype I] in
lemma constant {A : X → Mat I} (p : Continuous A) : Cells (fun _ => A) :=
  fun _ _ => Separated.const (p.matrix_elem _ _)

omit [Fintype I] in
lemma spin [DecidableEq I] (q : I → ℝ) :
    Cells (fun z (_ : X) => energy q z) :=
  fun _ _ => Separated.scalar (Hol.voltage _ _ _)

lemma mul (a : Cells T) (b : Cells U) : Cells (fun z x => T z x * U z x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Separated.sum (B:=fun k z x => T z x i k * U z x k j) (fun _ => (a _ _).mul (b _ _))

lemma tr (a : Cells T) : Separated (fun z x => trace (T z x)) :=
  Separated.sum (B:=fun i z x => T z x i i) (fun _ => a _ _)

end Cells

end Charge

#print axioms Charge.Separated.sum
#print axioms Charge.Cells.constant
#print axioms Charge.Cells.spin
#print axioms Charge.Cells.mul
#print axioms Charge.Cells.tr

end YMCS.Torus.WilsonLoop.Time
