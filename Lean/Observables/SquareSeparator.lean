import SquareWidthLimit

/-!
# Cross overlaps are controlled by the error of any binary readout
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open Matrix Strip.Cutoff Integrated
open scoped ComplexOrder MatrixOrder
variable {I ι ζ : Type} [Fintype I] [Fintype ι] [Fintype ζ] [DecidableEq I]
  {A B Q : Matrix I I ℂ} {F U : FieldM ι I} {M : FieldM ζ I}
  {p : ι → ℝ} {a v : ζ → ℝ} {q : ζ → ι → ℝ} {d : ℕ} {δ : ℝ}

lemma clipped (h : A.PosSemidef) (k : B.PosSemidef) (b : B.trace.re = 1)
    (l : Q.PosSemidef) (u : (1-Q).PosSemidef) :
    (Q*A*Q*B).trace.re ≤ (Q*A).trace.re := by
  have t := Words.trace_pair (weight_cap l h) k
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re,Matrix.smul_mul,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul] at t
  have i := Words.trace_pair u k
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,b] at i
  linarith only [t,mul_nonneg (Words.trace_pair l h) i]

theorem binary (h : A.PosSemidef) (k : B.PosSemidef)
    (a : A.trace.re = 1) (b : B.trace.re = 1)
    (l : Q.PosSemidef) (u : (1-Q).PosSemidef) :
    (A*B).trace.re ≤ 2 * (((1-Q)*A).trace.re + (Q*B).trace.re) := by
  have f := clipped h k b u (by rwa [sub_sub_cancel])
  have g := clipped k h a l u
  rw [trace_mul_comm _ A,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_comm _ Q,← Matrix.mul_assoc,← Matrix.mul_assoc] at g
  have v := h.mul_mul_conjTranspose_same ((1-Q)-Q)
  rw [conjTranspose_sub,u.1.eq,l.1.eq] at v
  have t := Words.trace_pair v k
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    trace_sub,Complex.sub_re] at t f ⊢
  linarith only [t,f,g]

#print axioms clipped
#print axioms binary

end YMCS.Five.Exterior.Slab.SquareSequence
