import PositivePair
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}


open MeasureTheory
open scoped Classical

namespace Comparison
open Cells Slice

/-- A common measurable acceptance probability. It can examine the
entire input and output. Gauge covariance is unnecessary here. -/
structure Cut (l : ℕ+) (M : Shape) where
  accept : Field (fine l M) → Field M → ℝ
  meas : Measurable (Function.uncurry accept)
  lo : ∀ U V, 0 ≤ accept U V
  hi : ∀ U V, accept U V ≤ 1

namespace Cut
variable {s : ℝ}

def whole (l : ℕ+) (M : Shape) : Cut l M where
  accept _ _ := 1
  meas := measurable_const
  lo _ _ := zero_le_one
  hi _ _ := le_rfl

def reject (c : Cut l M) : Cut l M where
  accept U V := 1 - c.accept U V
  meas := (measurable_const (a := (1:ℝ))).sub c.meas
  lo U V := sub_nonneg.mpr (c.hi U V)
  hi U V := sub_le_self _ (c.lo U V)

def K (c : Cut l M) (s : ℝ) (U : Field (fine l M)) (V : Field M) :=
  kernel l M s U V * c.accept U V

lemma measK (c : Cut l M) (s : ℝ) :
    Measurable (Function.uncurry (c.K s)) := (meas_kernel _ _ s).mul c.meas

lemma kernel_nn (s : ℝ) (U : Field (fine l M)) (V : Field M) :
    0 ≤ kernel l M s U V :=
  div_nonneg (prod_nonneg fun _ _ => (Real.exp_pos _).le) (pow_nonneg (normal_pos s).le _)

lemma nn (c : Cut l M) (s : ℝ) (U : Field (fine l M)) (V : Field M) :
    0 ≤ c.K s U V := mul_nonneg (kernel_nn s U V) (c.lo U V)

lemma bound (c : Cut l M) (hs : 0 ≤ s) (U : Field (fine l M)) (V : Field M) :
    ‖c.K s U V‖ ≤ 1 / normal s ^ Fintype.card (Site M × Axis) := by
  rw [Real.norm_of_nonneg (c.nn s U V)]
  exact (mul_le_of_le_one_right (kernel_nn _ _ _) (c.hi U V)).trans
    ((le_abs_self _).trans (kernel_bound hs U V))

section Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def applyK (c : Cut l M) (s : ℝ) (f : Field (fine l M) → E) (V : Field M) :=
  ∫ U, c.K s U V • f U ∂prior (fine l M)

variable {f : Field (fine l M) → E}

lemma joint (c : Cut l M) (hs : 0 ≤ s) (hf : Integrable f (prior (fine l M))) :
    Integrable (Function.uncurry fun U V => c.K s U V • f U)
      ((prior (fine l M)).prod (prior M)) := by
  exact (hf.comp_fst (prior M)).bdd_smul _ (c.measK s).aestronglyMeasurable
    (Eventually.of_forall fun p => c.bound hs p.1 p.2)

lemma fiber (c : Cut l M) (hs : 0 ≤ s) (hf : Integrable f (prior (fine l M)))
    (V : Field M) :
    Integrable (fun U => c.K s U V • f U) (prior (fine l M)) :=
  hf.bdd_smul (φ := fun U => c.K s U V) _ ((c.measK s).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun U => c.bound hs U V)

lemma meas_apply [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (c : Cut l M) (s : ℝ) (hf : Measurable f) : Measurable (c.applyK s f) := by
  have j : Measurable (Function.uncurry fun U V => c.K s U V • f U) :=
    (c.measK s).smul (hf.comp measurable_fst)
  exact j.stronglyMeasurable.integral_prod_left.measurable

lemma int_apply (c : Cut l M) (hs : 0 ≤ s) (hf : Integrable f (prior (fine l M))) :
    Integrable (c.applyK s f) (prior M) := (c.joint hs hf).integral_prod_right

theorem exact [CompleteSpace E] (hs : 0 ≤ s) (hf : Integrable f (prior (fine l M))) :
    (∫ V, (whole l M).applyK s f V ∂prior M) = ∫ U, f U ∂prior (fine l M) := by
  unfold applyK
  rw [← integral_integral_swap ((whole l M).joint hs hf)]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    simp only [K,whole,mul_one,integral_smul_const,kernel_mass,one_smul]

end Linear

lemma signed_eq (s : ℝ) (f : Field (fine l M) → ℂ) :
    (whole l M).applyK s f = push l M s f := by
  funext V
  simp only [applyK,push,integrand,K,whole,one_mul,Complex.real_smul,mul_comm]

end Cut

end Comparison

end
end YMCS.Torus.Vacuum
