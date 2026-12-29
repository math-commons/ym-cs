import SeamDates
/-!
# Two adjacent translates account for both parity classes
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}

variable {A : Type} [AddCommMonoid A]

lemma as_range {n : ℕ} [NeZero n] (f : ZMod n → A) :
    ∑ t, f t = ∑ i ∈ range n, f i := by
  rw [← (ZMod.finEquiv n).toEquiv.sum_comp f,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  change f (ZMod.finEquiv n i) = _
  congr 1
  apply ZMod.val_injective
  rw [ZMod.val_natCast_of_lt i.isLt]
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rfl

lemma doubled (n : ℕ) (f : ℕ → A) :
    ∑ i ∈ range n, (f (i+i) + f (i+i+1)) = ∑ i ∈ range (n+n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,show n+1+(n+1) = n+n+1+1 by omega,
      sum_range_succ,sum_range_succ]
    exact (add_assoc _ _ _).symm

lemma both {n : ℕ} [NeZero n] (f : ZMod n → A) :
    ∑ t, (f (t+t) + f (t+t+1)) = (∑ t, f t) + ∑ t, f t := by
  rw [as_range,as_range f]
  have a := doubled n (fun i => f i)
  simpa only [sum_range_add,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add] using a

#print axioms as_range
#print axioms both

end Seam

end YMCS.Marked.FiniteLevel.Flow
