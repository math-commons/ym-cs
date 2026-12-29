import CellSeal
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


namespace Mask
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
def both (f : Mask A) (g : Mask B) : Mask (A × B) :=
  (f.pull measurable_fst).mul (g.pull measurable_snd)
end Mask

variable [MeasurableSpace X] {l : ℕ}
def concat (e : l = m+1+n) (f : Mask (Patch X G m)) (g : Mask (Patch X G n)) :
    Mask (Patch X G l) :=
  (f.both g).pull (p := fun a => (left e a,right e a)) (by unfold left right; fun_prop)

omit [TopologicalSpace X] [TopologicalSpace G] [Group G] in
lemma concat_eq (e : l = m+1+n) (f : Mask (Patch X G m)) (g : Mask (Patch X G n))
    (a : Patch X G l) :
    (concat e f g).f a = f.f (left e a) * g.f (right e a) := rfl

end Strip

end Bridge

end
end YMCS.Torus
