import CellPatch
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Strip
open WilsonSlice TimeCycle
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G} {m n : ℕ}
  (W : Open X G J ν)


variable [Group X]

def openAt (a : Orbit X G n) : Patch X G n := (a.1,fun i => a.2 i.castSucc)
def lastBond (a : Orbit X G n) := a.2 (Fin.last n)
def closeAt (a : Patch X G n) (g : G) : Orbit X G n :=
  (a.1,Fin.lastCases g a.2)

omit [TopologicalSpace X] [TopologicalSpace G] [Group G] [MeasurableSpace G] [Group X] in
lemma open_close (a : Patch X G n) (g : G) : openAt (closeAt a g) = a := by
  ext <;> simp [openAt,closeAt]
omit [TopologicalSpace X] [TopologicalSpace G] [Group G] [MeasurableSpace G] [Group X] in
lemma last_close (a : Patch X G n) (g : G) : lastBond (closeAt a g) = g := by
  simp [lastBond,closeAt]

lemma running (a : Orbit X G n) (t : Fin (n+1)) :
    partialProduct (fun i => W.P (a.1 (finRotate _ i)) (a.1 i) (a.2 i) * W.M (a.1 i)) t =
    W.P (a.1 (finRotate _ t)) (a.1 t) (a.2 t) *
      chain W (read a.1) (read (openAt a).2) t.val := by
  induction t using Fin.induction with
  | zero =>
    rw [Fin.val_zero,chain,read_eq _ _ (by omega)]
    rfl
  | succ i ih =>
    rw [first,ih,Fin.val_succ,chain,read_eq _ _ (by omega),read_eq _ _ (by omega),
      read_eq _ _ i.isLt,show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    simp only [Matrix.mul_assoc]
    rfl

lemma orbit_walk (a : Orbit X G n) :
    W.walk a.1 a.2 =
    trace (W.P (fst (openAt a)) (lst (openAt a)) (lastBond a) * core W (openAt a)) := by
  rw [Open.walk,product,running W a,finRotate_last]
  rfl

lemma close_walk (a : Patch X G n) (g : G) :
    W.walk (closeAt a g).1 (closeAt a g).2 =
    trace (W.P (fst a) (lst a) g * core W a) := by
  rw [orbit_walk,open_close,last_close]

end Strip

end Bridge

end
end YMCS.Torus
