import SlabAmplitude

/-!
# A probability on cuts and a matrix mean without a scalar path law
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

structure Law (p : ι → ℝ) : Prop where
  pos : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

def avg (p : ι → ℝ) (F : ι → Matrix I I ℂ) :=
  ∑ x, (p x : ℂ) • F x

omit [Fintype I] in
lemma avg_eval (p : ι → ℝ) (F : ι → Matrix I I ℂ) (i j : I) :
    avg p F i j = ∑ x, (p x : ℂ)*F x i j := by
  simp [avg,Matrix.sum_apply]

lemma tr_avg (p : ι → ℝ) (F : ι → Matrix I I ℂ) :
    (avg p F).trace.re = ∑ x, p x * (F x).trace.re := by
  simp only [avg,trace_sum,trace_smul,Complex.re_sum,smul_eq_mul,Complex.re_ofReal_mul]

lemma tr_avg_mul (p : ι → ℝ) (F : ι → Matrix I I ℂ) (A : Matrix I I ℂ) :
    (avg p F * A).trace.re = ∑ x, p x * (F x * A).trace.re := by
  simp only [avg,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,
    smul_eq_mul,Complex.re_ofReal_mul]

lemma tr_mul_avg (p : ι → ℝ) (F : ι → Matrix I I ℂ) (A : Matrix I I ℂ) :
    (A * avg p F).trace.re = ∑ x, p x * (A * F x).trace.re := by
  rw [trace_mul_comm,tr_avg_mul]
  exact sum_congr rfl fun i _ => by rw [trace_mul_comm]

omit [Fintype I] in
lemma avg_psd (h : Law p) (a : ∀ x, (F x).PosSemidef) : (avg p F).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  refine sum_nonneg fun x _ => ?_
  exact ((a x).smul (show (0:ℂ) ≤ (p x:ℂ) from Complex.nonneg_iff.mpr ⟨h.pos _,rfl⟩)).nonneg

variable [DecidableEq I]

omit [Fintype I] in
lemma avg_compl (h : Law p) (F : ι → Matrix I I ℂ) :
    avg p (fun x => 1 - F x) = 1 - avg p F := by
  simp only [avg,smul_sub,sum_sub_distrib,← Finset.sum_smul,← Complex.ofReal_sum,h.total,
    Complex.ofReal_one,one_smul]

omit [Fintype I] in
lemma avg_effect (h : Law p) (a : ∀ x, (1-P x).PosSemidef) :
    (1 - avg p P).PosSemidef := by
  rw [← avg_compl h]
  exact avg_psd h a

omit [DecidableEq I] in
lemma avg_mass (h : Law p) (a : ∀ x, (F x).trace.re = 1) :
    (avg p F).trace.re = 1 := by simp [tr_avg,a,h.total]

lemma local_defect {X : Matrix I I ℂ} (u : A.PosSemidef) (b : (1-A).PosSemidef)
    (d : C.PosSemidef) (e : (((c:ℂ) • B + C) - X).PosSemidef) :
    ((1-A)*X).trace.re ≤ c*((1-A)*B).trace.re + C.trace.re := by
  have t := Words.trace_pair b e
  have a := Words.trace_pair u d
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,trace_sub,trace_add,
    trace_smul,smul_eq_mul,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul] at t
  rw [Matrix.sub_mul (1 : Matrix I I ℂ) A C,Matrix.one_mul,trace_sub,Complex.sub_re] at t
  linarith only [a,t]

#print axioms avg_eval
#print axioms tr_avg
#print axioms tr_avg_mul
#print axioms tr_mul_avg
#print axioms avg_psd
#print axioms avg_compl
#print axioms avg_effect
#print axioms avg_mass
#print axioms local_defect

end YMCS.Five.Exterior.Slab.Integrated
