import CellCopiesTurn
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

open WilsonSlice TimeCycle
open scoped Kronecker

variable [DecidableEq I]

def filled (I : Type) [Fintype I] [DecidableEq I] : Space I :=
  ⟨⟨Fintype.card I,by simp⟩,Singlet.full I⟩

lemma fixed_col {V : Mat I} (h : V.det = 1) (s : Space I) :
    turn V s (filled I) = if s = filled I then 1 else 0 := by
  rcases s with ⟨k,s⟩
  unfold filled turn
  by_cases q : k = ⟨Fintype.card I,by simp⟩
  · subst k
    rw [blockDiagonal'_apply_eq]
    simpa using Singlet.invariant V h s
  rw [blockDiagonal'_apply_ne _ _ _ q,if_neg (fun v => q (congrArg Sigma.fst v))]

lemma fixed_entry {B : Mat I} (h : B.PosSemidef) (D : Mat I) :
    layer B D (filled I) (filled I) = 1 := by
  unfold layer filled
  rw [blockDiagonal'_apply_eq]
  exact Singlet.compress B D h

end Bridge

end
end YMCS.Torus
