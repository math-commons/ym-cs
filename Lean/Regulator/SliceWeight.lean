import Fock
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# A polynomial slice weight with no inverse even at a singular pivot

Write U = [1, -C] and V = [0, 1] for the two block rows of the
triangular map. At positive B use a Schur complement. The block
determinant itself is defined for all B.
-/

namespace YMCS.SliceWeight
open Matrix Sector
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I]
    (k : ℕ) (U V : Matrix I J ℂ) (B : Matrix I I ℂ)

def free := Uᴴ * B⁻¹ * U + Vᴴ * B * V

def weight : Matrix (State J k) (State J k) ℂ := Matrix.of fun s t =>
  det (fromBlocks B (U.submatrix id (pick t)) (-(U.submatrix id (pick s))ᴴ)
    ((V.submatrix id (pick s))ᴴ * B * (V.submatrix id (pick t))))

omit [DecidableEq I] in
theorem restrict (s t : State J k) :
    (Uᴴ * B * U).submatrix (pick s) (pick t) =
        (U.submatrix id (pick s))ᴴ * B * U.submatrix id (pick t) := by
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ B _ id _ Function.bijective_id]
  rfl

theorem factor (hB : IsUnit B) : weight k U V B = B.det • Fock.lift k (free U V B) := by
  letI := hB.invertible
  ext s t
  rw [weight,of_apply,det_fromBlocks₁₁,invOf_eq_nonsing_inv,Matrix.neg_mul,Matrix.neg_mul,
    sub_neg_eq_add,add_comm,Matrix.smul_apply,smul_eq_mul,Fock.lift,of_apply,free,
    submatrix_add,Pi.add_apply,Pi.add_apply,restrict,restrict]

theorem continuous_weight :
    Continuous (fun A : Matrix I I ℂ => weight k U V A) := by
  apply continuous_matrix
  intro s t
  exact (continuous_id.matrix_fromBlocks continuous_const continuous_const
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)).matrix_det

variable [Fintype J]

theorem pos (h : B.PosDef) : (weight k U V B).PosSemidef := by
  rw [factor k U V B h.isUnit]
  apply PosSemidef.smul _ h.det_pos.le
  apply Fock.positive
  exact (h.posSemidef.inv.conjTranspose_mul_mul_same U).add
    (h.posSemidef.conjTranspose_mul_mul_same V)

open Filter Topology

theorem closed {L : Type*} [Fintype L] :
    IsClosed {M : Matrix L L ℂ | M.PosSemidef} := by
  simp only [posSemidef_iff_dotProduct_mulVec,IsHermitian,Set.setOf_and,Set.setOf_forall]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter ?_
  apply isClosed_iInter
  intro x
  exact isClosed_le continuous_const
    ((continuous_const (y := star x)).dotProduct (continuous_id.matrix_mulVec continuous_const))

omit [Fintype I] in
theorem loosen (h : B.PosSemidef) {s : ℝ} (hs : 0 < s) :
    (B+s • (1 : Matrix I I ℂ)).PosDef :=
  PosDef.posSemidef_add h (PosDef.smul PosDef.one hs)

theorem nonnegative (h : B.PosSemidef) : (weight k U V B).PosSemidef := by
  classical
  have t : Tendsto (fun r : ℝ => B + r • (1 : Matrix I I ℂ)) (𝓝[>] 0) (𝓝 B) := by
    simpa [ContinuousWithinAt] using! (continuous_const.add (continuous_id.smul
      (continuous_const (y := (1 : Matrix I I ℂ)))) :
        Continuous (fun r : ℝ => B + r • 1)).continuousWithinAt
          (x := 0) (s := Set.Ioi (0:ℝ))
  apply closed.mem_of_tendsto ((continuous_weight k U V).continuousAt.tendsto.comp t)
  exact (eventually_mem_nhdsWithin).mono fun r hr => pos k U V _ (loosen B h hr)

end
end YMCS.SliceWeight
