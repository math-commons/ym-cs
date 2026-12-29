import CompactMean
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

/-! Compact curvature energy on genuine SU(2) curves. No hypothesis
on second derivatives of the chosen coordinate charts is needed. -/

def color (m : Block) (i : Axis) : ℂ :=
  if i = 0 then (m 0 0).im else if i = 1 then (m 0 1).re else (m 0 1).im

def components (v : Tangent M) (i : Axis) : Cells.Angle M :=
  fun x j => color (v (x,j)) i

lemma real_color (m : Block) (i : Axis) : ((color m i).re : ℂ) = color m i := by
  fin_cases i <;> simp [color]

lemma real_data (v : Tangent M) (i : Axis) : Schur.RealField (components v i) := by
  funext x j
  exact real_color _ _

lemma color_add (m n : Block) (i : Axis) : color (m+n) i = color m i + color n i := by
  fin_cases i <;> simp [color]

lemma color_neg (m : Block) (i : Axis) : color (-m) i = -color m i := by
  fin_cases i <;> simp [color]

lemma color_sub (m n : Block) (i : Axis) : color (m-n) i = color m i - color n i := by
  rw [sub_eq_add_neg,color_add,color_neg,sub_eq_add_neg]

lemma tangent_quaternion {g : ℝ → SU} {v : Block}
    (h : Jet (fun t => (g t).val) v) : QuaternionForm v := by
  have e := (h.2 0 0).star
  have f := (h.2 0 1).star.neg
  have a (t) : (g t).val 1 1 = star ((g t).val 0 0) := (quaternion _).1
  have b (t) : (g t).val 1 0 = -star ((g t).val 0 1) := (quaternion _).2
  have a' := h.2 1 1
  have b' := h.2 1 0
  simp only [a] at a'
  simp only [b] at b'
  exact ⟨a'.unique e,b'.unique f⟩

lemma real_zero {g : ℝ → SU} {v : Block}
    (h : Jet (fun t => (g t).val) v) : (v 0 0).re = 0 := by
  have t := traceless h
  rw [trace_fin_two,(tangent_quaternion h).1] at t
  have e := congrArg Complex.re t
  simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at e
  linarith

def defect (g : SU) := 1 - g.val.trace.re / 2

lemma square (g : SU) :
    2 * defect g = Complex.normSq (g.val 0 0 - 1) + Complex.normSq (g.val 0 1) := by
  have t := congrArg Complex.re ((quaternion_det (quaternion g)).symm.trans
    (mem_specialUnitaryGroup_iff.mp g.property).2)
  rw [Complex.ofReal_re,Complex.one_re] at t
  rw [defect,trace_fin_two,(quaternion g).1,Complex.add_re,Complex.conj_re,
    Complex.normSq_sub,Complex.normSq_one,map_one,mul_one]
  linarith

lemma scaled {f : ℝ → ℂ} {u : ℂ} (h : HasDerivAt f u 0) :
    Tendsto (fun t : ℝ => Complex.normSq (f t - f 0) / t^2)
      (𝓝[≠] 0) (𝓝 (Complex.normSq u)) := by
  have e := Complex.continuous_normSq.continuousAt.tendsto.comp h.tendsto_slope_zero
  refine e.congr' (Eventually.of_forall (fun t => ?_))
  simp only [Function.comp_apply,zero_add,Complex.real_smul,Complex.ofReal_inv,
    map_mul,map_inv₀,Complex.normSq_ofReal,sq,div_eq_mul_inv,mul_comm]

lemma color_sq {v : Block} (hv : (v 0 0).re = 0) :
    ∑ i, Complex.normSq (color v i) = Complex.normSq (v 0 0) + Complex.normSq (v 0 1) := by
  rw [Fin.sum_univ_three]
  norm_num [color,Complex.normSq_apply,hv,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]
  ring

theorem variation {g : ℝ → SU} {v : Block} (h : Jet (fun t => (g t).val) v) :
    Tendsto (fun t : ℝ => 2 * defect (g t) / t^2)
      (𝓝[≠] 0) (𝓝 (∑ i, Complex.normSq (color v i))) := by
  rw [color_sq (real_zero h)]
  have e := (scaled (h.2 0 0)).add (scaled (h.2 0 1))
  simpa only [square,add_div,h.1,one_apply_eq,show (1:Block) 0 1 = 0 by simp [one_apply],
    sub_zero] using e

end
end YMCS.Torus.Vacuum
