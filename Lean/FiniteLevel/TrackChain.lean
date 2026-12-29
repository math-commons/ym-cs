import TrackGram
/-!
# The periodic rectangular trace identity at independently marked dates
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

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable [DecidableEq I] [DecidableEq J] {n : ℕ}

lemma chain (Q : Fin (n+1) → Matrix I J ℂ) (B : Fin (n+1) → Mat J) :
    trace (rprod (fun i => Q i * B i * (Q i)ᴴ)) =
    trace (rprod (fun i => ((Q (finRotate _ i))ᴴ * Q i) * B i)) := by
  let R i := (Q (finRotate _ i))ᴴ
  let L i := Q i * B i
  have t (i : Fin n) : R i.castSucc = (Q i.succ)ᴴ := by
    have e : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simp only [R,e]
  have h := Charge.close (1:Mat I) L R
  simp only [reverse_eq,Matrix.mul_one,Matrix.one_mul,t,← Matrix.mul_assoc] at h
  simp only [R,L,finRotate_last,← Matrix.mul_assoc] at h
  rw [h,rprod_cons,trace_mul_comm]

lemma tr_average {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    {m : ℕ} {Y : Fin m → X → Mat I} (h : ∀ i, Continuous (Y i)) :
    (∫ x, trace (rprod (fun i => Y i (x i))) ∂(iid μ m)) =
    trace (rprod (fun i => ∫ y, Y i y ∂μ)) := by
  rw [← Strip.mean_trace (intm _ (varying h)),average μ h]

#print axioms chain
#print axioms tr_average

end Track
end YMCS.Torus.WilsonLoop.Time
