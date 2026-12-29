import CloverReduced
import StripCutWordBandEventL2WilsonJoined
import MarkedIntegral
/-! Express the exact clover leaves in real Wilson coordinates. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}


open Matrix

def loss (A : SU) : ℝ := 1 - halfTrace A

lemma loss_range (A : SU) : 0 ≤ loss A ∧ loss A ≤ 2 := by
  unfold loss
  obtain ⟨u,v⟩ := abs_le.mp (half_bounds A)
  constructor <;> linarith

lemma loss_one : loss 1 = 0 := by
  simp [loss,halfTrace]

lemma trace_half (A : SU) : A.val.trace = 2 * (halfTrace A : ℂ) := by
  unfold halfTrace
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.conj_eq_iff_re.mp (real_trace A)]
  ring

lemma linear_sine (A : SU) :
    leafSine A = (A.val + A.val) - (2 * (halfTrace A : ℂ)) • (1 : Torus.Block) := by
  have h := trace_scalar A
  rw [← Complex.coe_smul, Complex.conj_eq_iff_re.mp (real_trace A),trace_half] at h
  rw [← h,leafSine]
  abel

lemma sine_trace (A B : SU) :
    (leafSine A * leafSine B).trace =
      8 * ((halfTrace A * halfTrace B - halfTrace (A⁻¹*B) : ℝ) : ℂ) := by
  have c : (A.val*B.val).trace = 2 * (halfTrace (A*B) : ℂ) := trace_half (A*B)
  have t : (1 : Torus.Block).trace = 2 := by simp [Color]
  have p := trace_pair A B
  rw [show halfTrace (A⁻¹*B) = 2*halfTrace A*halfTrace B-halfTrace (A*B) by linarith only [p]]
  simp only [linear_sine,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,trace_add,trace_sub,
    trace_smul,smul_eq_mul,c,t,trace_half,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_ofNat]
  ring

end YMCS.Marked.Stencil
end
