import Sector
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Matrix

/-!
# The full finite fermion trace

Every occupied subset is counted once, including the empty subset.
Sectors are kept separate to allow singular slice pivots later.
-/

namespace YMCS.Fock
open Sector Matrix Finset
noncomputable section

variable {I R : Type*} [Fintype I] [CommRing R] (k : ℕ)

def lift (X : Matrix I I R) : Matrix (State I k) (State I k) R :=
  Matrix.of fun s t => det (X.submatrix (pick s) (pick t))

theorem multiply (X Y : Matrix I I R) :
    lift k (X*Y) = lift k X * lift k Y := by
  ext s t
  simp only [lift,of_apply,Matrix.mul_apply]
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,cauchy_binet]
  rfl

omit [Fintype I] in
theorem adjoint [StarRing R] (X : Matrix I I R) :
    lift k Xᴴ = (lift k X)ᴴ := by
  ext s t
  exact det_conjTranspose (X.submatrix (pick t) (pick s))

open scoped MatrixOrder ComplexOrder in
theorem positive {X : Matrix I I ℂ} (h : X.PosSemidef) : (lift k X).PosSemidef := by
  classical
  obtain ⟨A,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [star_eq_conjTranspose,multiply,adjoint]
  exact posSemidef_conjTranspose_mul_self _

variable [DecidableEq I]

omit [Fintype I] in
theorem occupied (s : State I k) (X : Matrix I I R) :
    lift k X s s = det (X.submatrix (Subtype.val : s.val → I) Subtype.val) :=
  det_submatrix_equiv_self (enumerate s) (X.submatrix (Subtype.val : s.val → I) Subtype.val)

omit [Fintype I] in
theorem id_sector : lift k (1 : Matrix I I R) = 1 := by
  ext s t
  by_cases e : s = t
  · subst t
    rw [one_apply_eq,occupied]
    rw [submatrix_one _ Subtype.val_injective,det_one]
  have ns : ¬s.val ⊆ t.val := by
    intro le
    exact e (Subtype.ext (eq_of_subset_of_card_le le (by rw [s.property,t.property])))
  obtain ⟨a,ha,hna⟩ := not_subset.mp ns
  obtain ⟨i,hi⟩ := (enumerate s).surjective ⟨a,ha⟩
  rw [one_apply_ne e]
  apply det_eq_zero_of_row_eq_zero i
  intro j
  rw [submatrix_apply,one_apply_ne]
  intro same
  have hei : pick s i = a := congrArg Subtype.val hi
  exact hna (by rw [← hei,same]; exact pick_mem t _)

abbrev Slices (I : Type*) [Fintype I] :=
  (k : Fin (Fintype.card I + 1)) × State I k.val

def subsetEquiv (I : Type*) [Fintype I] : Slices I ≃ Finset I where
  toFun u := u.2.val
  invFun s := ⟨⟨s.card,Nat.lt_succ_of_le (card_le_univ _)⟩,s,rfl⟩
  left_inv := by
    rintro ⟨⟨k,hk⟩,s,e⟩
    dsimp at e
    subst k
    rfl
  right_inv _ := rfl

theorem sum_trace (X : Matrix I I R) :
    (∑ k : Fin (Fintype.card I + 1), trace (lift k.val X)) = det (1+X) := by
  have h : det (1 + X) = ∑ s : Finset I, det (s.piecewise X (1 : Matrix I I R)) := by
    rw [add_comm]
    exact detRowAlternating.map_add_univ X (1 : Matrix I I R)
  rw [h]
  have t := Fintype.sum_equiv (subsetEquiv I) (fun z => lift z.1.val X z.2 z.2)
    (fun s => det (s.piecewise X (1 : Matrix I I R))) (fun z => by
      rw [occupied]
      exact (det_piecewise_one_eq_submatrix_det X z.2.val).symm)
  rw [Fintype.sum_sigma] at t
  exact t

end
end YMCS.Fock
