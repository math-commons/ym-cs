import SeamEquivariance
/-!
# Only the last bond changes
The spin lift is applied after transporting to the shifted first field.
The specialization at zero is the original polynomial walk.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open Matrix MeasureTheory Torus.Bridge Torus.Bridge.Strip WilsonSlice
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.Operator
attribute [local instance] mENorm
variable {X G I J : Type} [TopologicalSpace X] [MeasurableSpace X] [Group X]
  [TopologicalSpace G] [Group G] [MeasurableSpace G]
  [Fintype I] [Fintype J] {μ : Measure X} {ν : Measure G} {q n k : ℕ}
  {W : Open X G J ν}
variable (u : Motion q μ J) (T : Gate W I) (m : ℤ)

open TimeCycle

def endStep (u : Motion q μ J) (m : ℤ) (W : Open X G J ν)
    (a : Orbit X G n) (i : Fin (n+1)) :=
  if i = Fin.last n then
    u.spin m * W.P (u.shift (-m) (a.1 0)) (a.1 i) (a.2 i)
  else W.P (a.1 (finRotate _ i)) (a.1 i) (a.2 i)

lemma running_step (a : Orbit X G n) (t : Fin (n+1)) :
    partialProduct (fun i => endStep u m W a i * W.M (a.1 i)) t =
    endStep u m W a t * chain W (Strip.read a.1) (Strip.read (openAt a).2) t.val := by
  induction t using Fin.induction with
  | zero =>
    rw [Fin.val_zero,chain,Strip.read_eq _ _ (by omega)]
    rfl
  | succ i ih =>
    have e : endStep u m W a i.castSucc = W.P (a.1 i.succ) (a.1 i.castSucc) (a.2 i.castSucc) := by
      rw [endStep,if_neg (Fin.castSucc_ne_last i),
        show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    rw [first,ih,Fin.val_succ,chain,Strip.read_eq _ _ (by omega),Strip.read_eq _ _ (by omega),
      Strip.read_eq _ _ i.isLt,e]
    simp only [Matrix.mul_assoc]
    rfl

theorem loop_product (a : Orbit X G n) :
    loop u m W a = Matrix.trace (product (fun i => endStep u m W a i * W.M (a.1 i))) := by
  rw [product,running_step,endStep,if_pos rfl]
  rfl

omit [Group X] in
lemma chain_zero {u : Motion q μ J} (h : Equivariant u W)
    (x : ℕ → X) (v : ℕ → G) (n : ℕ) :
    chain W x v n * u.spin 0 = chain W x v n := by
  induction n with
  | zero => exact h.identity _
  | succ n ih => rw [chain,Matrix.mul_assoc _ (chain _ _ _ _) _,ih]

lemma loop_zero {u : Motion q μ J} (h : Equivariant u W) (a : Orbit X G n) :
    loop u 0 W a = W.walk a.1 a.2 := by
  rw [loop,closing,neg_zero,u.zero,orbit_walk,Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc,Strip.core,chain_zero h]

end Momentum

#print axioms Momentum.running_step
#print axioms Momentum.loop_product
#print axioms Momentum.chain_zero
#print axioms Momentum.loop_zero

end FiveBox
end YMCS.Marked.FiniteLevel
