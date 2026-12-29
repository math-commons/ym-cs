import CellReflect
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


variable [Group X] {l r : ℕ}
omit [TopologicalSpace X] [TopologicalSpace G] [MeasurableSpace G] in
lemma full_crop (a : Patch X G n) : crop n a 0 = a := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [crop,zero_add,read_eq _ _ i.isLt]

omit [TopologicalSpace X] [TopologicalSpace G] [MeasurableSpace G] in
lemma cut_crop (a : Patch X G l) (k : ℕ) (s : ℕ) (p : k+r ≤ n) :
    crop r (crop n a s) k = crop r a (s+k) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [crop] <;> rw [read_eq _ _ (by omega)] <;> simp [add_assoc]

variable [MeasurableSpace X]
def piece (f : Mask (Patch X G r)) (a : Patch X G n) (i : ℕ) :=
  f.f (crop r a (2*i*(r+1))) * f.f (mirror (crop r a ((2*i+1)*(r+1))))


omit [TopologicalSpace X] [TopologicalSpace G] in
lemma first_piece (e : l = m+1+n) (f : Mask (Patch X G r)) (a : Patch X G l)
    (i : ℕ) (p : 2*(i+1)*(r+1) ≤ m+1) : piece f (left e a) i = piece f a i := by
  have e₀ : 2*i*(r+1)+r ≤ m := by nlinarith
  have e₁ : (2*i+1)*(r+1)+r ≤ m := by nlinarith
  rw [piece,piece,match_left,cut_crop _ _ _ e₀,cut_crop _ _ _ e₁,zero_add,zero_add]

end Strip

end Bridge

end
end YMCS.Torus
