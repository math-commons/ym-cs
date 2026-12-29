import SchurReal
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

/-! The matrix returned by the mean rule is an actual SU(2) link.
The quaternion condition is linear over the reals and survives
averaging. The fallback is part of the definition, including far from
the perturbative ball. -/

def QuaternionForm (m : Block) : Prop :=
  m 1 1 = conj (m 0 0) ∧ m 1 0 = -conj (m 0 1)

lemma quaternion (g : SU) : QuaternionForm g.val := by
  have eq : g.valᴴ = g.val.adjugate := inv_adjugate g
  have a := congrArg (fun m : Block => m 0 0) eq
  have b := congrArg (fun m : Block => m 1 0) eq
  simp only [conjTranspose_apply,Complex.star_def,adjugate_fin_two] at a b
  change conj (g.val 0 0) = g.val 1 1 at a
  change conj (g.val 0 1) = -g.val 1 0 at b
  exact ⟨a.symm,by rw [b,neg_neg]⟩

lemma quaternion_adjugate {m : Block} (hm : QuaternionForm m) :
    mᴴ = m.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjTranspose_apply,adjugate_fin_two,hm.1,hm.2]

lemma quaternion_det {m : Block} (hm : QuaternionForm m) :
    m.det = ((Complex.normSq (m 0 0) + Complex.normSq (m 0 1):ℝ):ℂ) := by
  rw [det_fin_two,hm.1,hm.2,mul_neg,sub_neg_eq_add,Complex.mul_conj,Complex.mul_conj,
    Complex.ofReal_add]

lemma normalize_mem {m : Block} (hm : QuaternionForm m) (fallback : SU) :
    Prediction.choose m fallback.val ∈ SU := by
  unfold Prediction.choose
  split
  case isFalse => exact fallback.property
  case isTrue h =>
    have pos : 0 < Prediction.size m := by linarith
    have r : 0 ≤ m.det.re := by
      rw [quaternion_det hm,Complex.ofReal_re]
      exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have s : (Prediction.size m:ℂ)^2 = m.det := by
      unfold Prediction.size
      rw [← Complex.ofReal_pow,Real.sq_sqrt r,quaternion_det hm,Complex.ofReal_re]
    have nz := Complex.ofReal_ne_zero.mpr pos.ne'
    have n : ((Prediction.size m:ℂ)⁻¹)^2 * m.det = 1 := by
      rw [← s,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ nz)]
    refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,?_⟩
    · rw [star_eq_conjTranspose,conjTranspose_smul,star_inv₀,Complex.star_def,
        Complex.conj_ofReal,quaternion_adjugate hm,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.mul_adjugate,smul_smul,smul_smul,← sq,n,one_smul]
    · rw [Matrix.det_smul]
      simpa [Color] using n

lemma average_mem {J : Type*} [Fintype J] (w : J → ℂ) (hw : ∀ j, conj (w j) = w j)
    (U : J → SU) : QuaternionForm (avg w (fun j => (U j).val)) := by
  constructor
  · simp only [avg,of_apply,map_sum,map_mul,hw,fun j => (quaternion (U j)).1]
  · simp only [avg,of_apply,map_sum,map_mul,hw,fun j => (quaternion (U j)).2,
      mul_neg,sum_neg_distrib]

def predict (l : ℕ+) (M : Shape) (U : Field (Cells.fine l M)) : Field M :=
  fun e => ⟨Cells.predict l M U e.1 e.2,by
    unfold Cells.predict Prediction.prediction
    apply normalize_mem
    apply average_mem
    intro j
    simp [Cells.grid]⟩

abbrev Tangent (M : Shape) := Site M × Axis → Block

def atIdentity (U : ℝ → Field M) (v : Tangent M) :=
  ∀ e, Jet (fun t => (U t e).val) (v e)

def linearMean (l : ℕ+) (M : Shape) (v : Tangent (Cells.fine l M)) : Tangent M :=
  fun e => Matrix.of fun i j => (Cells.grid l M).full (component v i j) e.1 e.2

theorem predict_jet {U : ℝ → Field (Cells.fine l M)} {v : Tangent (Cells.fine l M)}
    (h : atIdentity U v) : atIdentity (fun t => predict l M (U t)) (linearMean l M v) := by
  rintro ⟨x,a⟩
  refine ⟨?_,fun i j => Cells.derivative h x a i j⟩
  exact (Prediction.derivative h (Cells.start l x) (Cells.grid l M).w (Cells.grid l M).sum
    (fun r => Cells.walks l r ++ (TreeQuotient.segment a l.val ++
      TreeQuotient.rev (Cells.walks l r))) (TreeQuotient.segment a l.val)).1

end
end YMCS.Torus.Vacuum
