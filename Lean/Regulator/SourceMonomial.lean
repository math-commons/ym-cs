import PhysicalParameters

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)
open MeasureTheory
open YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
variable (G : RootIndex l M → HighSeries l M)
variable {P : Parameters} {C : ℝ}


def atSource (s : Scale l m H) (P : Parameters) (X : Modes l M) : Slot l M → ℝ :=
  (P.t / scaleHigh s) • (fun i => X i.1 i.2)

variable (P : Parameters) (X : Modes l M) (hx : ∀ i, ‖X i‖ ≤ P.δ/P.t)

include hx in
lemma atSource_small (a : Tuning s C P) (i : Slot l M) : |atSource s P X i| ≤ 1 := by
  have p := positive_high s
  have t := P.tp
  rw [atSource,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < P.t / scaleHigh s)]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (hx i.1))
    (by positivity : 0 ≤ P.t / scaleHigh s)) ?_
  · rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  · rw [div_mul_div_comm,div_le_iff₀ (by positivity),one_mul,mul_comm P.t]
    exact mul_le_mul_of_nonneg_right (clip_size s a) t.le

lemma atSource_back : sourceX (scaleHigh s) P.t (atSource s P X) = X := by
  have p := positive_high s
  have t := P.tp
  rw [sourceX,atSource,wave_scale,smul_smul,show scaleHigh s / P.t * (P.t / scaleHigh s) = 1
    by field_simp,one_smul]
  rfl

lemma actual_powers {t R : ℝ} (h : 0 < t) {n q p : ℕ} (a : n = p + q) (x c : ℂ) :
    (t:ℂ)^p * x * (((R:ℂ)^n)⁻¹ * c) =
      (↑(t^q):ℂ)⁻¹ * (((↑(t/R):ℂ)^n * x) * c) := by
  have w : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  rw [Complex.ofReal_pow,Complex.ofReal_div,div_pow,div_eq_mul_inv,
    show (t:ℂ)^n = (t:ℂ)^p * (t:ℂ)^q by rw [a,pow_add]]
  field_simp

def summand (G : RootIndex l M → HighSeries l M) (t : ℝ) (u : Slot l M → ℝ)
    (a : RootIndex l M × (Slot l M →₀ ℕ)) :=
  (↑(t^surplus a.1):ℂ)⁻¹ *
    (YMCS.Occurrence.power (fun i => u i) a.2 * entry a.2 (G a.1))

include hx in
lemma source_term (a : Label l M) :
    (vertices s G).term P X a = summand G P.t (atSource s P X) a.val := by
  have e (i : Free l M) : Input.clip P (X i) = X i := if_pos (hx i)
  simp only [Input.term,e,vertices,coefficient,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_prod]
  erw [slot_product a.val.2 X,summand,atSource,value_scaled]
  exact actual_powers P.tp (relations a).1 _ _


end
end YMCS.Torus.Vacuum.Slice
