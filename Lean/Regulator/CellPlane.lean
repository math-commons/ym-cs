import CellShift
import CellLayer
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

namespace Plane
open WilsonSlice
variable {N : Shape} {n : ℕ}

abbrev Base (N : Shape) := ZMod (N 0).val × ZMod (N 1).val
abbrev Row (N : Shape) := Color × Base N
abbrev Edge (N : Shape) := Base N × Fin 2
abbrev Links (N : Shape) := Edge N → SU
abbrev Line (N : Shape) := Base N → SU

def join (x : Base N) (t : ZMod (N 2).val) : Site N
  | 0 => x.1
  | 1 => x.2
  | 2 => t

def clock (e : (N 2).val = n+1) : Fin (n+1) ≃ ZMod (N 2).val :=
  (finCongr e.symm).trans (ZMod.finEquiv (N 2).val).toEquiv

lemma clock_val (e : (N 2).val = n+1) (t : Fin (n+1)) :
    (clock e t).val = t.val := by
  suffices ∀ (m : ℕ) [NeZero m] (e : m = n+1),
      (ZMod.finEquiv m (finCongr e.symm t)).val = t.val from this _ e
  intro m _ q
  subst m
  rfl

lemma clock_next (e : (N 2).val = n+1) (t : Fin (n+1)) :
    clock e (finRotate _ t) = clock e t + 1 := by
  change ZMod.finEquiv _ (finCongr _ _) = ZMod.finEquiv _ (finCongr _ _) + 1
  rw [← map_one (ZMod.finEquiv (N 2).val),← map_add]
  apply congrArg
  suffices ∀ (m : ℕ) [NeZero m] (e : m = n+1),
      finCongr e.symm (finRotate _ t) = finCongr e.symm t + 1 from this _ e
  intro m _ q
  subst m
  simp

def point (e : (N 2).val = n+1) : Base N × Fin (n+1) ≃ Site N where
  toFun a := join a.1 (clock e a.2)
  invFun x := ((x 0,x 1),(clock e).symm (x 2))
  left_inv := by rintro ⟨x,t⟩; simp [join]
  right_inv := by
    intro x
    funext i
    fin_cases i <;> simp [join]

def δ (i : Fin 2) (x : Base N) : Base N :=
  if i = 0 then (x.1+1,x.2) else (x.1,x.2+1)

def χ (i : Fin 2) (x : Base N) := seam (join x 0) i.castSucc

lemma δ_injective (i : Fin 2) : Function.Injective (δ (N := N) i) := by
  rintro ⟨x,y⟩ ⟨z,w⟩
  fin_cases i <;> simp [δ]

lemma χ_unit (i : Fin 2) (x : Base N) : χ i x * conj (χ i x) = 1 := by
  unfold χ seam
  split <;> simp

end Plane

end Bridge

end
end YMCS.Torus
