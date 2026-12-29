import CutPurity

/-!
# Normalize positive cut matrices including zero-mass cuts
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
variable {ι I : Type} [Fintype ι] [Fintype I]
  {p : ι → ℝ} {P F D : ι → Matrix I I ℂ}
  {A B C : Matrix I I ℂ} {c v ε : ℝ} {r : ℕ}

def normalize (A : Matrix I I ℂ) := ((A.trace.re)⁻¹ : ℝ) • A

lemma trace_pos (h : A.PosSemidef) : 0 ≤ A.trace.re :=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

lemma no_mass (h : A.PosSemidef) (j : A.trace.re = 0) : A = 0 := by
  have z : A.trace = 0 :=
    Complex.ext j (Complex.nonneg_iff.mp h.trace_nonneg).2.symm
  let U := CFC.sqrt A
  have e : Uᴴ * U = A := by
    rw [(CFC.sqrt_nonneg A).posSemidef.1.eq,← sq]
    exact CFC.sq_sqrt A
  have q : U = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp ((congrArg Matrix.trace e).trans z)
  rw [← e,q,Matrix.mul_zero]

lemma normalize_unit (j : 0 < A.trace.re) : (normalize A).trace.re = 1 := by
  rw [normalize,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,inv_mul_cancel₀ j.ne']

lemma normalize_psd (h : A.PosSemidef) : (normalize A).PosSemidef :=
  h.smul (inv_nonneg.mpr (trace_pos h))

def probability (F : FieldM ι I) (x : ι) := (F x).trace.re / (∑ i, F i).trace.re

/-- At a null cut the choice of state has no effect. -/
def posterior (F : FieldM ι I) (x : ι) :=
  if (F x).trace.re = 0 then normalize (∑ i, F i) else normalize (F x)

structure PositiveCuts (F : FieldM ι I) : Prop where
  pos : ∀ x, (F x).PosSemidef
  live : 0 < (∑ x, F x).trace.re

lemma PositiveCuts.sum_psd (s : PositiveCuts F) : (∑ x, F x).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun x _ => (s.pos x).nonneg)

lemma PositiveCuts.law (s : PositiveCuts F) : Law (probability F) := by
  refine ⟨fun x => div_nonneg (trace_pos (s.pos x)) s.live.le,?_⟩
  simp only [probability,← sum_div,← Complex.re_sum,← trace_sum]
  exact div_self s.live.ne'

lemma PositiveCuts.unit (s : PositiveCuts F) (x : ι) : (posterior F x).trace.re = 1 := by
  unfold posterior
  split
  · exact normalize_unit s.live
  next q => exact normalize_unit ((trace_pos (s.pos x)).lt_of_ne (Ne.symm q))

lemma PositiveCuts.states (s : PositiveCuts F) (x : ι) : (posterior F x).PosSemidef := by
  unfold posterior
  split
  · exact normalize_psd s.sum_psd
  exact normalize_psd (s.pos x)

lemma PositiveCuts.point (s : PositiveCuts F) (x : ι) :
    (probability F x : ℂ) • posterior F x = ((∑ i, F i).trace.re)⁻¹ • F x := by
  rw [Complex.coe_smul,probability,posterior]
  split
  next e =>
    rw [e,zero_div,zero_smul,no_mass (s.pos x) e,smul_zero]
  next e =>
    rw [normalize,smul_smul,show (F x).trace.re / (∑ i, F i).trace.re *
      ((F x).trace.re)⁻¹ = ((∑ i, F i).trace.re)⁻¹ by field_simp]

theorem PositiveCuts.mean (s : PositiveCuts F) :
    avg (probability F) (posterior F) = normalize (∑ x, F x) := by
  simp only [avg,s.point,← Finset.smul_sum,normalize]

#print axioms trace_pos
#print axioms no_mass
#print axioms normalize_unit
#print axioms normalize_psd
#print axioms PositiveCuts.sum_psd
#print axioms PositiveCuts.law
#print axioms PositiveCuts.unit
#print axioms PositiveCuts.states
#print axioms PositiveCuts.point
#print axioms PositiveCuts.mean

end YMCS.Five.Exterior.Slab.Integrated
