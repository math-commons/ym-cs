import CellPlane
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

variable (e : (N 2).val = n+1)

lemma point_space (x : Base N) (t : Fin (n+1)) (i : Fin 2) :
    Torus.step (point e (x,t)) i.castSucc = point e (δ i x,t) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [Torus.step,point,join,δ] <;> rfl

lemma point_time (x : Base N) (t : Fin (n+1)) :
    Torus.step (point e (x,t)) 2 = point e (x,finRotate _ t) := by
  funext j
  fin_cases j <;> simp [Torus.step,point,join]
  simpa using (clock_next e t).symm

lemma sign_space (x : Base N) (t : Fin (n+1)) (i : Fin 2) :
    seam (point e (x,t)) i.castSucc = χ i x := by
  fin_cases i <;> rfl

lemma sign_time (x : Base N) (t : Fin (n+1)) :
    seam (point e (x,t)) 2 = if t = Fin.last n then -1 else 1 := by
  change (if (clock e t).val + 1 = _ then _ else _) = _
  rw [clock_val]
  simp [e,Fin.ext_iff]

def links (U : Field N) (t : Fin (n+1)) : Links N :=
  fun a => U (point e (a.1,t),a.2.castSucc)

def line (U : Field N) (t : Fin (n+1)) : Line N :=
  fun x => U (point e (x,t),2)

def A (X : Links N) (i : Fin 2) := move (δ i) (χ i) (fun x => X (x,i))

lemma spatial (X : Links N) (i : Fin 2) : (A X i)ᴴ * A X i = 1 :=
  move_unitary _ _ _ (δ_injective i) (χ_unit i)

lemma A_cont (i : Fin 2) : Continuous (fun X : Links N => A X i) :=
  (move_continuous _ _).comp (continuous_pi fun _ => continuous_apply _)

abbrev Path (N : Shape) (n : ℕ) := Row N × Fin (n+1)

def shiftOn (U : Field N) (i : Axis) : Mat (Path N n) :=
  Matrix.of fun a b => shift U i (point e (a.1.2,a.2)) (point e (b.1.2,b.2)) a.1.1 b.1.1

lemma along (U : Field N) (i : Fin 2) :
    shiftOn e U i.castSucc = blockDiagonal (fun t => A (links e U t) i) := by
  ext ⟨⟨c,x⟩,t⟩ ⟨⟨d,y⟩,s⟩
  by_cases h : t = s <;>
    simp [shiftOn,shift,point_space,sign_space,blockDiagonal_apply,A,move,links,h]

end Plane

end Bridge

end
end YMCS.Torus
