import CellSplice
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


variable {l : ℕ}

def separate (e : l = m+1+n) (a : Patch X G l) :=
  ((left e a, right e a), link e a)

omit [TopologicalSpace X] [TopologicalSpace G] [Group G] [MeasurableSpace G] in
lemma onto (e : l = m+1+n) : Function.Surjective (separate (X := X) (G := G) e) := by
  rintro ⟨⟨a,b⟩,g⟩
  let x := fun i : Fin (l+1) =>
    if h : i.val ≤ m then a.1 ⟨i,by omega⟩ else b.1 ⟨i.val-(m+1),by omega⟩
  let v := fun i : Fin l =>
    if h : i.val < m then a.2 ⟨i,h⟩ else
      if p : i.val = m then g else b.2 ⟨i.val-(m+1),by omega⟩
  refine ⟨(x,v),Prod.ext (Prod.ext ?_ ?_) ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [separate,left,x,show i.val ≤ m by omega]
    · simp [separate,left,v]
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [separate,right,x,show ¬m+1+i.val ≤ m by omega]
    · simp [separate,right,v,show ¬m+1+i.val < m by omega,show ¬m+1+i.val = m by omega]
  · simp [separate,link,v]

omit [Group G] [MeasurableSpace G] in
lemma separate_cont (e : l = m+1+n) :
    Continuous (separate (X := X) (G := G) e) := by
  unfold separate left right link
  fun_prop

omit [Group G] [MeasurableSpace G] in
lemma split_cont :
    Continuous (fun a : Orbit X G n => (openAt a,lastBond a)) := by
  unfold openAt lastBond
  fun_prop

end Strip

end Bridge

end
end YMCS.Torus
