import CutCompress

/-!
# A trace-one update which admits noncommuting and overlapping cut classes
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

lemma root_data (h : A.PosSemidef) :
    ∃ X : Matrix I I ℂ, X.IsHermitian ∧ X * X = A := by
  refine ⟨CFC.sqrt A,(CFC.sqrt_nonneg A).posSemidef.1,?_⟩
  rw [← sq]
  exact CFC.sq_sqrt A

lemma weight_cap (q : Q.PosSemidef) (h : A.PosSemidef) :
    ((Q*A).trace.re • Q - Q*A*Q).PosSemidef := by
  obtain ⟨X,j,k⟩ := root_data q
  have s := h.mul_mul_conjTranspose_same X
  rw [j.eq] at s
  have u := (trace_majorant s).mul_mul_conjTranspose_same X
  rwa [j.eq,trace_mul_cycle,k,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,k,← Matrix.mul_assoc,← Matrix.mul_assoc,k,
    Matrix.mul_assoc _ X X,k] at u

lemma normalized_loss (q : Q.PosSemidef) (s : (1-Q).PosSemidef)
    (h : A.PosSemidef) (m : A.trace.re = 1) (p : 0 < (Q*A).trace.re) :
    (Q*A).trace.re - (Q*A*Q*A).trace.re / (Q*A).trace.re ≤ 1 - (A*A).trace.re := by
  obtain ⟨X,j,k⟩ := root_data h
  have a := q.mul_mul_conjTranspose_same X
  have b := s.mul_mul_conjTranspose_same X
  rw [j.eq] at a b
  have e : X*Q*X+X*(1-Q)*X=A := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,add_sub_cancel,k]
  have t : (X*Q*X).trace = (Q*A).trace := by
    rw [trace_mul_cycle,k,trace_mul_comm]
  have v : ((X*Q*X)*(X*Q*X)).trace = (Q*A*Q*A).trace := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ X X,k,trace_mul_cycle]
    simp only [← Matrix.mul_assoc,k]
    rw [trace_mul_comm]
    simp only [← Matrix.mul_assoc]
  have w := compress_loss a b (by rw [e,m]) (by rwa [t])
  rwa [e,t,v] at w

/-- Subtract Q A Q / tr(Q A) from the unallocated effect Q.
The cost of the new allocation is at most one unit of trace. -/
theorem allocate (q : Q.PosSemidef) (s : (1-Q).PosSemidef)
    (h : A.PosSemidef) (m : A.trace.re = 1) :
    ∃ B : Matrix I I ℂ, B.PosSemidef ∧ (Q-B).PosSemidef ∧ B.trace.re ≤ 1 ∧
      ((Q-B)*A).trace.re ≤ 1 - (A*A).trace.re := by
  rcases (Words.trace_pair q h).eq_or_lt with p|p
  · refine ⟨0,PosSemidef.zero,by rwa [sub_zero],by simp,?_⟩
    have k := square_bound h
    rw [m] at k
    rw [sub_zero,← p]
    linarith only [k]
  have a := h.mul_mul_conjTranspose_same Q
  rw [q.1.eq] at a
  refine ⟨(Q*A).trace.re⁻¹ • (Q*A*Q),a.smul (inv_nonneg.mpr p.le),?_,?_,?_⟩
  · have u := (weight_cap q h).smul (inv_nonneg.mpr p.le)
    rwa [smul_sub,smul_smul,inv_mul_cancel₀ p.ne',one_smul] at u
  · have f := Words.trace_pair (by
      obtain ⟨X,j,k⟩ := root_data q
      have l := s.mul_mul_conjTranspose_same X
      have e : X * Q * X = Q * Q := by rw [← k];simp only [Matrix.mul_assoc]
      rwa [j.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,k,e] at l : (Q-Q*Q).PosSemidef) h
    rw [Matrix.sub_mul,trace_sub,Complex.sub_re] at f
    rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul,trace_mul_cycle,
      inv_mul_le_iff₀ p,mul_one]
    exact sub_nonneg.mp f
  · rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,Complex.sub_re,trace_smul,
      Complex.real_smul,Complex.re_ofReal_mul,← div_eq_inv_mul]
    exact normalized_loss q s h m p

#print axioms root_data
#print axioms weight_cap
#print axioms normalized_loss
#print axioms allocate

end YMCS.Five.Exterior.Slab.Integrated
