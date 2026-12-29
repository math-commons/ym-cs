import WatchStar
/-!
# Product of distinct matrix means on a row of independent sites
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {Z : Type} [TopologicalSpace Z] [DecidableEq I] {n : ℕ}
  {Y : Fin n → Z → Mat I}

lemma varying (c : ∀ i, Continuous (Y i)) :
    Continuous (fun z : Fin n → Z => rprod (fun i => Y i (z i))) :=
  rprod_cont.comp (continuous_pi fun i => (c i).comp (continuous_apply i))

variable [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (μ : Measure Z) [IsProbabilityMeasure μ]

lemma average (c : ∀ i, Continuous (Y i)) :
    (∫ z, rprod (fun i => Y i (z i)) ∂(iid μ n)) =
      rprod (fun i => ∫ a, Y i a ∂μ) := by
  induction n with
  | zero => simp [rprod_zero]
  | succ n ih =>
    rw [head μ (varying c)]
    simp only [rprod_cons,Fin.cons_succ,Fin.cons_zero]
    have h : ∀ i : Fin n, Continuous (Y i.succ) := fun i => c i.succ
    simp_rw [right (iid μ n) _ (varying (Y:=fun i => Y i.succ) h),
      ih (Y:=fun i => Y i.succ) h]
    rw [left μ _ (c _)]

lemma put_first (F : Z → Mat I) (a : Continuous F) (c : ∀ i, Continuous (Y i)) :
    (∫ z, F (z 0) * rprod (fun i => Y i (z i.succ)) ∂(iid μ (n+1))) =
    (∫ x, F x ∂μ) * rprod (fun i => ∫ y, Y i y ∂μ) := by
  have h : Continuous (fun z : Fin (n+1) → Z =>
      F (z 0) * rprod (fun i => Y i (z i.succ))) :=
    (a.comp (continuous_apply _)).matrix_mul
      ((varying c).comp (continuous_pi fun i => continuous_apply i.succ))
  rw [head μ h]
  simp only [Fin.cons_zero,Fin.cons_succ]
  simp_rw [left (iid μ n) _ (varying c),average μ c]
  exact right μ _ a

#print axioms average
#print axioms put_first

end Watch
end YMCS.Torus.WilsonLoop.Time
