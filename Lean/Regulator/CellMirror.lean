import CellPatchLaw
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


def mirror (a : Patch X G n) : Patch X G n :=
  (fun i => a.1 i.rev, fun i => (a.2 i.rev)⁻¹)

omit [TopologicalSpace X] [TopologicalSpace G] [MeasurableSpace G] in
lemma twice (a : Patch X G n) : mirror (mirror a) = a := by
  ext <;> simp [mirror]

variable [Group X]
lemma mirror_core (a : Patch X G n) : core W (mirror a) = (core W a)ᴴ := by
  rw [core,core,adjoint]
  apply eq_chain
  · intro i p
    rw [read_eq _ _ (by omega),read_eq _ _ (by omega)]
    simp only [mirror,Fin.rev]
    exact congrArg a.1 (Fin.ext (by simp))
  intro i p
  rw [read_eq _ _ (by omega),read_eq _ _ (by omega)]
  simp only [mirror,Fin.rev]
  exact congrArg Inv.inv (congrArg a.2 (Fin.ext (by simp; omega)))

omit [TopologicalSpace X] [TopologicalSpace G] [Group X] [MeasurableSpace G] in
lemma backwards (a : Patch X G n) :
    fst (mirror a) = lst a ∧ lst (mirror a) = fst a := by
  simp [fst,lst,mirror]

end Strip

end Bridge

end
end YMCS.Torus
