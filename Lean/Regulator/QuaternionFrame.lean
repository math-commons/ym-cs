import AnalyticLinks
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Prediction Germ
noncomputable section
variable {M : Shape}


def pairQ : ℂ × ℂ →ₗ[ℝ] Block where
  toFun z := !![z.1,z.2; -conj z.2,conj z.1]
  map_add' z w := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r z := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]

lemma pair_form (z : ℂ × ℂ) : QuaternionForm (pairQ z) := ⟨rfl,rfl⟩

lemma pair_recovers (g : SU) : pairQ (g.val 0 0,g.val 0 1) = g.val := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact (quaternion g).2.symm
  · exact (quaternion g).1.symm

lemma pair_pos {z : ℂ × ℂ} (hz : z ≠ 0) : 0 < (pairQ z).det.re := by
  rw [quaternion_det (pair_form z),Complex.ofReal_re]
  change 0 < Complex.normSq z.1 + Complex.normSq z.2
  by_cases h : z.1 = 0
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
      (Complex.normSq_pos.mpr (fun p => hz (Prod.ext h p)))
  exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)

lemma pair_normalize {m : Block} (hm : QuaternionForm m) (r : 0 < m.det.re) :
    (Prediction.size m:ℂ)⁻¹ • m ∈ SU := by
  have pos : 0 < Prediction.size m := Real.sqrt_pos.mpr r
  have s : (Prediction.size m:ℂ)^2 = m.det := by
    unfold Prediction.size
    rw [← Complex.ofReal_pow,Real.sq_sqrt r.le,quaternion_det hm,Complex.ofReal_re]
  have nz := Complex.ofReal_ne_zero.mpr pos.ne'
  have n : ((Prediction.size m:ℂ)⁻¹)^2 * m.det = 1 := by
    rw [← s,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ nz)]
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,?_⟩
  · rw [star_eq_conjTranspose,conjTranspose_smul,star_inv₀,Complex.star_def,
      Complex.conj_ofReal,quaternion_adjugate hm,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_adjugate,smul_smul,smul_smul,← sq,n,one_smul]
  · rw [Matrix.det_smul]
    simpa [Color] using n

end
end YMCS.Torus.Vacuum.Slice.Continuation
