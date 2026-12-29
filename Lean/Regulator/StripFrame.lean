import Mathlib.Analysis.Matrix.PosDef
import StripDissemination
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Mat (I : Type) := Matrix I I ℂ
def diag (x : I → ℝ) : Mat I := diagonal fun i => (x i : ℂ)

structure Frame (T : Mat I) where
  U : Mat I
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  e : I → ℝ
  nn : ∀ i, 0 ≤ e i
  split : T = U * diag e * Uᴴ

variable {T : Mat I}

def frame (h : T.PosSemidef) : Frame T where
  U := h.1.eigenvectorUnitary.val
  left := h.1.eigenvectorUnitary.property.1
  right := h.1.eigenvectorUnitary.property.2
  e := h.1.eigenvalues
  nn := h.eigenvalues_nonneg
  split := h.1.spectral_theorem

variable (F : Frame T)

lemma Frame.pow (k : ℕ) :
    T^k = F.U * diag (fun i => F.e i ^ k) * F.Uᴴ := by
  have p (x : I → ℝ) : diag (fun i => x i ^ k) = (diag x)^k := by
    simp [diag,diagonal_pow,Pi.pow_def]
  rw [p]
  clear p
  induction k with
  | zero => simp [F.right]
  | succ k ih =>
    rw [pow_succ,pow_succ,ih]
    conv_lhs => rhs; rw [F.split]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc F.Uᴴ F.U,F.left,Matrix.one_mul]

lemma Frame.trace (k : ℕ) :
    (T^k).trace = ↑(∑ i, F.e i ^ k) := by
  rw [F.pow k,trace_mul_cycle,F.left,Matrix.one_mul,diag,trace_diagonal]
  simp

lemma Frame.read :
    F.Uᴴ * T * F.U = diag F.e := by
  conv_lhs => lhs; rhs; rw [F.split]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc F.Uᴴ F.U,F.left,Matrix.one_mul,Matrix.mul_one]

end Cut
end
end YMCS.StripPrice
