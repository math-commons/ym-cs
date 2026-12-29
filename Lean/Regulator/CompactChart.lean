import StationaryHessian
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

/-- The real chart retains three independent coordinates per link.
Its closed balls do not impose a choice of complex matrix norm. -/
abbrev Space (M : Shape) := Site M × Axis → Axis → ℝ
def lift (x : Space M) : Field M := fun e => curve (x e) 1
def vel (x : Space M) : Tangent M := fun e => algebra (x e)
def coord (U : Field M) : Space M := fun e i =>
  ((U e).val 0 0).re⁻¹ * (color (U e).val i).re

lemma size_line (a : Axis → ℝ) : 1 ≤ Prediction.size (line a 1) := by
  unfold Prediction.size
  rw [quaternion_det (quaternion_line _ _),Complex.ofReal_re]
  apply Real.one_le_sqrt.mpr
  simp [line,algebra,Complex.normSq_apply,one_apply]
  nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]

lemma cont_line : Continuous (fun a => line a 1) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [line,algebra,one_apply] <;> fun_prop

lemma cont_size : Continuous Prediction.size :=
  (Complex.continuous_re.comp continuous_id.matrix_det).sqrt

theorem cont_lift : Continuous (lift (M := M)) := by
  apply continuous_pi
  intro e
  apply continuous_induced_rng.mpr
  change Continuous (fun x : Space M => Prediction.choose (line (x e) 1) (1:SU).val)
  have b (x : Space M) : 1/2 ≤ Prediction.size (line (x e) 1) :=
    le_trans (by norm_num) (size_line _)
  simp only [Prediction.choose, if_pos (b _)]
  have g : Continuous (fun x : Space M => line (x e) 1) := cont_line.comp (continuous_apply e)
  exact ((Complex.continuous_ofReal.comp (cont_size.comp g)).inv₀
    (fun x => Complex.ofReal_ne_zero.mpr (show 0 < Prediction.size (line (x e) 1)
      from lt_of_lt_of_le zero_lt_one (size_line _)).ne')).smul g

lemma lift_zero : lift (0 : Space M) = 1 := by
  funext e
  apply Subtype.ext
  have h : line (0:Axis → ℝ) 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [line,algebra]
  change Prediction.choose (line (0:Axis → ℝ) 1) (1:SU).val = 1
  simp [h, Prediction.choose, Prediction.size]

theorem cont_coord : Tendsto (coord (M := M)) (𝓝 1) (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro e
  rw [tendsto_pi_nhds]
  intro i
  have h : ContinuousAt (fun U : Field M => coord U e i) 1 := by
    have m (j) : Continuous (fun U : Field M => (U e).val 0 j) :=
      (continuous_apply e).subtype_val.matrix_elem 0 j
    have a := Complex.continuous_re.comp (m 0)
    have b : Continuous (fun U : Field M => (color (U e).val i).re) := by
      unfold color
      split_ifs <;> simp only [Complex.ofReal_re]
      · exact Complex.continuous_im.comp (m 0)
      · exact Complex.continuous_re.comp (m 1)
      · exact Complex.continuous_im.comp (m 1)
    exact (a.continuousAt.inv₀ (by simp)).mul b.continuousAt
  have he : coord (1:Field M) e i = 0 := by simp [coord,color,one_apply]
  rw [← show coord (1:Field M) e i = (0:Space M) e i from he]
  exact h.tendsto

lemma coord_line (U : Field M) (e : Site M × Axis) (he : 0 < ((U e).val 0 0).re) :
    line (coord U e) 1 = (((U e).val 0 0).re⁻¹:ℝ) • (U e).val := by
  obtain ⟨a,b⟩ := quaternion (U e)
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [line,algebra,coord,color,one_apply,show (2:Axis) ≠ 0 by decide,
      show (2:Axis) ≠ 1 by decide,a,b,inv_mul_cancel₀ he.ne']

lemma recover (U : Field M) (e : Site M × Axis) (he : 0 < ((U e).val 0 0).re) :
    lift (coord U) e = U e := by
  let c := ((U e).val 0 0).re⁻¹
  have h : line (coord U e) 1 = (c:ℂ) • (U e).val := by
    rw [coord_line U e he]
    exact (Complex.coe_smul c (U e).val).symm
  have d := (mem_specialUnitaryGroup_iff.mp (U e).property).2
  have hc : 0 < c := inv_pos.mpr he
  have hs : Prediction.size (line (coord U e) 1) = c := by
    rw [Prediction.size,h,Matrix.det_smul,d,mul_one,← Complex.ofReal_pow,
      Complex.ofReal_re,show Fintype.card Color = 2 by simp [Color],Real.sqrt_sq hc.le]
  have hq : 1/2 ≤ Prediction.size (line (coord U e) 1) :=
    le_trans (by norm_num) (size_line _)
  apply Subtype.ext
  change Prediction.choose (line (coord U e) 1) (1:SU).val = _
  rw [Prediction.choose,if_pos hq,hs,h,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')]

theorem recover_near : ∀ᶠ U in 𝓝 (1:Field M), lift (coord U) = U := by
  simp only [funext_iff,eventually_all]
  intro e
  have h : Continuous (fun U : Field M => ((U e).val 0 0).re) :=
    Complex.continuous_re.comp ((continuous_apply e).subtype_val.matrix_elem 0 0)
  have hh : ∀ᶠ U in 𝓝 (1:Field M), 0 < ((U e).val 0 0).re :=
    (h.tendsto 1).eventually (lt_mem_nhds (by simp))
  filter_upwards [hh] with U he using recover U e he

end
end YMCS.Torus.Vacuum
