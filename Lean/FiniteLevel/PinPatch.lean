import WallShare
/-!
# Replacing the first slice commutes with opening and shortening a time strip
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

variable {n : ℕ}

def replace (x : X) (a : Fin (n+1) → X) := fun i => if i = 0 then x else a i

lemma replace_cont (x : X) : Continuous (replace (n:=n) x) := by
  apply continuous_pi
  intro i
  unfold replace
  split
  · exact continuous_const
  exact continuous_apply _

def onPath (x : X) (a : Patch X G n) : Patch X G n := (replace x a.1,a.2)
def onOrbit (x : X) (a : Orbit X G n) : Orbit X G n := (replace x a.1,a.2)

lemma onPath_cont (x : X) : Continuous (onPath (G:=G) (n:=n) x) :=
  ((replace_cont x).comp continuous_fst).prodMk continuous_snd

omit [TopologicalSpace X] [TopologicalSpace G]

theorem set_open (x : X) (a : Orbit X G n) :
    openAt (onOrbit x a) = onPath x (openAt a) := rfl

theorem fst_set (x : X) (a : Patch X G n) : fst (onPath x a) = x := by
  simp [fst,onPath,replace]

theorem separate_set (x : X) (a : Patch X G (n+1)) :
    Torus.Bridge.Strip.separate (m:=n) (n:=0) rfl (onPath x a) =
      ((onPath x (left (m:=n) (n:=0) rfl a),right (m:=n) (n:=0) rfl a),
        link (m:=n) (n:=0) rfl a) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · refine Prod.ext (funext fun i => ?_) rfl
    simp only [Torus.Bridge.Strip.separate,left,onPath,replace,Fin.ext_iff,Fin.val_zero]
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [Torus.Bridge.Strip.separate,right,onPath,replace,Fin.ext_iff,Fin.val_zero]
  split
  · omega
  rfl

#print axioms replace_cont
#print axioms onPath_cont
#print axioms set_open
#print axioms fst_set
#print axioms separate_set

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
