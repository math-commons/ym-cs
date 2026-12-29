import CellOrbit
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


variable [Group X] {l : ℕ}
def left (e : l = m+1+n) (a : Patch X G l) : Patch X G m :=
  (fun i => a.1 ⟨i,by omega⟩,fun i => a.2 ⟨i,by omega⟩)

def right (e : l = m+1+n) (a : Patch X G l) : Patch X G n :=
  (fun i => a.1 ⟨m+1+i,by omega⟩,fun i => a.2 ⟨m+1+i,by omega⟩)

def link (e : l = m+1+n) (a : Patch X G l) := a.2 ⟨m,by omega⟩

omit [TopologicalSpace X] [TopologicalSpace G] [MeasurableSpace G] in
lemma match_left (e : l = m+1+n) (a : Patch X G l) : left e a = crop m a 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [crop,zero_add,left] <;> rw [read_eq _ _ (by omega)]

omit [TopologicalSpace X] [TopologicalSpace G] [MeasurableSpace G] in
lemma match_right (e : l = m+1+n) (a : Patch X G l) : right e a = crop n a (m+1) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [crop,right] <;> rw [read_eq _ _ (by omega)]

lemma splice (e : l = m+1+n) (a : Patch X G l) :
    core W a = core W (right e a) * W.P (fst (right e a)) (lst (left e a)) (link e a) *
      core W (left e a) := by
  subst l
  rw [core,append,match_left,match_right,crop_core,crop_core]
  simp only [fst,lst,crop,Fin.val_zero,Fin.val_last,add_zero,zero_add]
  rw [read_eq a.2 m (by omega)]
  rfl

omit [TopologicalSpace X] [TopologicalSpace G] [Group X] [Group G] [MeasurableSpace G] in
lemma borders (e : l = m+1+n) (a : Patch X G l) :
    fst a = fst (left e a) ∧ lst a = lst (right e a) := by
  subst l
  exact ⟨rfl,rfl⟩

end Strip

end Bridge

end
end YMCS.Torus
