import CutActual

/-!
# Compressing a density against an arbitrary positive contraction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Matrix
open scoped ComplexOrder MatrixOrder
open Strip.Cutoff
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C Q P : Matrix I I ℂ} {d : ℝ}

lemma trace_majorant (h : A.PosSemidef) :
    (A.trace.re • (1 : Matrix I I ℂ) - A).PosSemidef := by
  let F := YMCS.StripPrice.Cut.frame h
  have z : A.trace.re = ∑ i, F.e i := by
    simpa only [pow_one,Complex.ofReal_re] using congrArg Complex.re (F.trace 1)
  have p : (A.trace.re • (1 : Matrix I I ℂ) - YMCS.StripPrice.Cut.diag F.e).PosSemidef := by
    rw [show A.trace.re • (1 : Matrix I I ℂ) - YMCS.StripPrice.Cut.diag F.e =
        diagonal (fun i => ((A.trace.re - F.e i:ℝ):ℂ)) by
      ext i j : 1
      by_cases e : i = j
      · simp [e,YMCS.StripPrice.Cut.diag]
      · simp [e,YMCS.StripPrice.Cut.diag,one_apply]]
    refine PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨?_,rfl⟩
    rw [Complex.ofReal_re,z]
    exact sub_nonneg.mpr (single_le_sum (fun i _ => F.nn i) (mem_univ i))
  have l := p.mul_mul_conjTranspose_same F.U
  rwa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    F.right,← F.split] at l

lemma square_bound (h : A.PosSemidef) : (A*A).trace.re ≤ A.trace.re ^ 2 := by
  have q := Words.trace_pair (trace_majorant h) h
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,Complex.sub_re,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul] at q
  linarith only [q]

lemma cross_bound (h : A.PosSemidef) (k : B.PosSemidef) (d : ℝ) :
    2*d*(A*B).trace.re ≤ ((A*A).trace.re+d^2)*B.trace.re := by
  have c := posSemidef_conjTranspose_mul_self (A - d • (1 : Matrix I I ℂ))
  rw [conjTranspose_sub,h.1.eq,conjTranspose_smul,star_trivial,conjTranspose_one] at c
  have p := Words.trace_pair c k
  have u := Words.trace_pair (trace_majorant (h.pow 2)) k
  simp only [sq,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,trace_sub,Complex.sub_re,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul] at p u
  linarith only [p,u]

/-- The impurity multiplied by the mass is monotone in positive order. -/
lemma compress_loss (h : A.PosSemidef) (k : B.PosSemidef)
    (e : (A+B).trace.re = 1) (p : 0 < A.trace.re) :
    A.trace.re - (A*A).trace.re / A.trace.re ≤ 1 - ((A+B)*(A+B)).trace.re := by
  have c := cross_bound h k A.trace.re
  rw [trace_add,Complex.add_re] at e
  have b : B.trace.re = 1 - A.trace.re := by linarith only [e]
  have u := mul_le_mul_of_nonneg_left (square_bound k) p.le
  rw [b] at u c
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,trace_add,
    Complex.add_re,Complex.add_re,Complex.add_re,trace_mul_comm B A,
    sub_le_comm,le_div_iff₀ p]
  linarith only [c,u]

#print axioms trace_majorant
#print axioms square_bound
#print axioms cross_bound
#print axioms compress_loss

end YMCS.Five.Exterior.Slab.Integrated
