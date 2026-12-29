import SliceWeight
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# One Wilson slice in the basis of temporal gamma eigenvectors

V goes from the next slice to the current frame. The seam sign is
already in the time shift. The upper and lower spin spaces have the
same index type I.
-/

namespace YMCS.WilsonSlice
open Matrix
noncomputable section

abbrev Mat (I : Type*) := Matrix I I ℂ
abbrev Spin (I : Type*) := Mat (I ⊕ I)

variable {I : Type*} [Fintype I] [DecidableEq I] (B C V : Mat I)

def top := fromCols (1 : Mat I) (-C)

def bottom (I : Type*) [DecidableEq I] : Matrix I (I ⊕ I) ℂ := fromCols 0 1

def rotation : Spin I := fromBlocks Vᴴ 0 0 Vᴴ

def pivot : Spin I := fromBlocks (B * V) 0 (-Cᴴ * V) (-V)

def incoming : Spin I := fromBlocks 1 (-C) 0 (-B)

def advance := rotation V * SliceWeight.free (top C) (bottom I) B

theorem transfer :
    SliceWeight.free (top C) (bottom I) B =
    fromBlocks B⁻¹ (-(B⁻¹ * C)) (-(Cᴴ * B⁻¹)) (Cᴴ * B⁻¹ * C + B) := by
  unfold SliceWeight.free top bottom
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul,fromRows_mul_fromCols,fromRows_mul,fromRows_mul_fromCols,fromBlocks_add]
  simp

theorem send (h : V * Vᴴ = 1) (u : IsUnit B) :
    pivot B C V * advance B C V = incoming B C := by
  have hb : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (u.map Matrix.detMonoidHom)
  rw [advance,← Matrix.mul_assoc,pivot,rotation,fromBlocks_multiply,transfer]
  simp only [Matrix.mul_assoc B V,Matrix.mul_assoc (-Cᴴ) V,Matrix.neg_mul V,
    h,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  rw [fromBlocks_multiply,incoming]
  simp [← Matrix.mul_assoc,hb]

theorem prefactor (hv : V.det = 1) :
    (pivot B C V).det = (-1:ℂ) ^ Fintype.card I * B.det := by
  simp [pivot,det_fromBlocks_zero₁₂,det_mul,det_neg,hv,mul_comm]

end
end YMCS.WilsonSlice
