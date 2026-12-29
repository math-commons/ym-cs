import WallStep
/-!
# Opening the cyclic matrix product at its last temporal link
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

open scoped Matrix.Norms.Operator
attribute [local instance] mENorm

namespace Step
variable (A : Step X G J) {n : ℕ}

open TimeCycle

def along [DecidableEq J] (x : ℕ → X) (v : ℕ → G) : ℕ → Mat J
  | 0 => 1
  | n+1 => A.run (x (n+1)) (x n) (v n) * along x v n

variable [DecidableEq J]

lemma same {x y : ℕ → X} {v w : ℕ → G}
    (h : ∀ i ≤ n, x i = y i) (q : ∀ i < n, v i = w i) :
    A.along x v n = A.along y w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [along,along,h _ le_rfl,h _ (by omega),q n (by omega),
      ih (fun i p => h i (by omega)) (fun i p => q i (by omega))]

variable [Group X] [Group G]

def path (a : Patch X G n) := A.along (Strip.read a.1) (Strip.read a.2) n

lemma path_cont : Continuous (A.path (n:=n)) := by
  suffices ∀ m, Continuous (fun a : Patch X G n =>
      A.along (Strip.read a.1) (Strip.read a.2) m) from this n
  intro m
  have x (i : ℕ) : Continuous (fun a : Patch X G n => Strip.read a.1 i) :=
    (read_cont _ i).comp continuous_fst
  have v (i : ℕ) : Continuous (fun a : Patch X G n => Strip.read a.2 i) :=
    (read_cont _ i).comp continuous_snd
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact (A.smooth (x _) (x _) (v _)).matrix_mul ih

def circuit (a : Orbit X G n) :=
  trace (Bridge.product (fun i => A.run (a.1 (finRotate _ i)) (a.1 i) (a.2 i)))

lemma running (a : Orbit X G n) (t : Fin (n+1)) :
    partialProduct (fun i => A.run (a.1 (finRotate _ i)) (a.1 i) (a.2 i)) t =
    A.run (a.1 (finRotate _ t)) (a.1 t) (a.2 t) *
      A.along (Strip.read a.1) (Strip.read (openAt a).2) t.val := by
  induction t using Fin.induction with
  | zero => simp only [Fin.val_zero,along,Matrix.mul_one]; rfl
  | succ i ih =>
    rw [first,ih,Fin.val_succ,along,read_eq _ _ (by omega),read_eq _ _ (by omega),
      read_eq _ _ i.isLt,show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    rfl

theorem opening (a : Orbit X G n) :
    A.circuit a = trace (A.run (fst (openAt a)) (lst (openAt a)) (lastBond a) *
      A.path (openAt a)) := by
  rw [circuit,Bridge.product,running,finRotate_last]
  rfl

theorem at_end (a : Patch X G (n+1)) :
    A.path a = A.run (lst a) (lst (left (m:=n) (n:=0) rfl a))
      (link (m:=n) (n:=0) rfl a) * A.path (left (m:=n) (n:=0) rfl a) := by
  rw [path,along,read_eq _ _ (by omega),read_eq _ _ (by omega),read_eq _ _ (by omega)]
  congr 1
  apply same
  · intro i h; rw [read_eq _ _ (by omega),read_eq _ _ (by omega)]; rfl
  intro i h
  rw [read_eq _ _ (by omega),read_eq _ _ (by omega)]
  rfl

end Step

#print axioms Step.same
#print axioms Step.path_cont
#print axioms Step.running
#print axioms Step.opening
#print axioms Step.at_end

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
