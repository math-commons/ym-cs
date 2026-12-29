import MassDensity
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}


structure Test (M : Shape) where
  w : Field M → ℝ
  meas : Measurable w
  lo : ∀ U, 0 ≤ w U
  hi : ∀ U, w U ≤ 1

namespace Test
variable (f : Test M)

def sure (M : Shape) : Test M where
  w _ := 1
  meas := measurable_const
  lo _ := zero_le_one
  hi _ := le_rfl

def restrict (A : Set (Field M)) (h : MeasurableSet A) : Test M where
  w := A.indicator f.w
  meas := f.meas.indicator h
  lo _ := Set.indicator_nonneg (fun _ _ => f.lo _) _
  hi U := by rw [Set.indicator]; split; exact f.hi _; exact zero_le_one

lemma bdd (V : Field M) : ‖f.w V‖ ≤ 1 := by rw [Real.norm_of_nonneg (f.lo _)]; exact f.hi _

theorem weight {F : Field M → ℝ} (h : Integrable F (prior M)) :
    Integrable (fun V => F V * f.w V) (prior M) :=
  h.mul_bdd f.meas.aestronglyMeasurable (Eventually.of_forall f.bdd)

def variation (Y : Laws M) := ∫ V, ‖Y.a V‖ * f.w V ∂prior M
def signed (Y : Laws M) := ∫ V, f.w V • Y.a V ∂prior M
def pure (Y : Laws M) := ∫ V, Y.e V * f.w V ∂prior M
def doubled (Y : Laws M) := ∫ V, Y.p V * f.w V ∂prior M

theorem signed_le (Y : Laws M) : ‖f.signed Y‖ ≤ f.variation Y := by
  unfold signed variation
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  exact Eventually.of_forall fun V => by
    simp only [norm_smul,Real.norm_of_nonneg (f.lo V),mul_comm]

theorem on_cap (Y : Laws M) (A : Set (Field M)) (h : MeasurableSet A) :
    (f.restrict A h).variation Y = ∫ V in A, ‖Y.a V‖ * f.w V ∂prior M := by
  rw [variation,← integral_indicator h]
  exact integral_congr_ae (Eventually.of_forall fun V => by
    simp only [restrict,Set.indicator]; split <;> simp)

theorem cap_total (Y : Laws M) (A : Set (Field M)) (h : MeasurableSet A) :
    ((sure M).restrict A h).variation Y = ∫ V in A, ‖Y.a V‖ ∂prior M := by
  simp only [on_cap,sure,mul_one]

variable {N : Shape} {W : Laws N} {X Y : Laws M}

def rare (W : Laws N) (Y : Laws M) (D : ℝ) :=
  f.pure Y / W.zE ≤ Real.exp (-D) ∧ f.doubled Y / W.zP ≤ Real.exp (-D)

theorem dominate (w : W.positive) (d : (X.sub Y).good) {D : ℝ}
    (a : f.rare W X D) : f.rare W Y D := by
  exact ⟨(div_le_div_of_nonneg_right
    (integral_mono (f.weight Y.ie) (f.weight X.ie) (fun V =>
      mul_le_mul_of_nonneg_right (sub_nonneg.mp (d V).left) (f.lo V))) w.1.le).trans a.1,
    (div_le_div_of_nonneg_right
      (integral_mono (f.weight Y.ip) (f.weight X.ip) (fun V =>
        mul_le_mul_of_nonneg_right (sub_nonneg.mp (d V).right) (f.lo V))) w.2.le).trans a.2⟩

theorem probability (r : Run W X Y) (g : W.good) (w : W.positive) :
    f.rare W Y 0 := by
  have d := r.subprobability g
  have k := (r.pairs g).1
  rw [rare,neg_zero,Real.exp_zero,div_le_one w.1,div_le_one w.2]
  exact ⟨(integral_mono (f.weight Y.ie) Y.ie fun V =>
    mul_le_of_le_one_right (k V).left (f.hi V)).trans d.1,
    (integral_mono (f.weight Y.ip) Y.ip fun V =>
      mul_le_of_le_one_right (k V).right (f.hi V)).trans d.2⟩

theorem mean_rare {D : ℝ} (a : f.rare W Y D) :
    (∫ V, W.mixture Y V * f.w V ∂prior M) ≤ Real.exp (-D) := by
  have e (V : Field M) : W.mixture Y V * f.w V =
      (Y.e V * f.w V / W.zE + Y.p V * f.w V / W.zP)/2 := by
    unfold Laws.mixture
    ring
  simp_rw [e]
  rw [integral_div,integral_add ((f.weight Y.ie).div_const _) ((f.weight Y.ip).div_const _),
    integral_div,integral_div]
  change (f.pure Y / W.zE + f.doubled Y / W.zP)/2 ≤ _
  linarith only [a.1,a.2]

end Test

end
end YMCS.Torus.Vacuum.Comparison
