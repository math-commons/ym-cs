import StripPolar
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

variable {T A : Mat I} (F : Frame T) (G : Frame (Aᴴ * A))
def left := F.Uᴴ * A * G.U
def right := F.Uᴴ * G.U

lemma gram_left :
    (left F G)ᴴ * left F G = diag G.e := by
  unfold left
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc F.U F.Uᴴ,F.right,Matrix.one_mul]
  simpa only [Matrix.mul_assoc] using G.read

lemma gram_right : (right F G)ᴴ * right F G = 1 := by
  unfold right
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc F.U,
      F.right,Matrix.one_mul,G.left]

include G in
lemma read_diag (i : I) :
    (F.Uᴴ * A * F.U) i i = ∑ j, (left F G) i j * conj (right F G i j) := by
  rw [show (∑ j, (left F G) i j * conj (right F G i j)) =
      (left F G * (right F G)ᴴ) i i by simp [mul_apply]]
  unfold left right
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc _ G.U,
    ← Matrix.mul_assoc G.U,G.right,Matrix.one_mul]

lemma read_trace (k : ℕ) :
    (A * T^k).trace = ∑ i, (F.Uᴴ * A * F.U) i i * ↑(F.e i ^ k) := by
  rw [F.pow k,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp only [Matrix.trace,diag,diag_apply,mul_diagonal]

end Cut
end
end YMCS.StripPrice
