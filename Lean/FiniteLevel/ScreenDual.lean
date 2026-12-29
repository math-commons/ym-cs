import ScreenLimit
/-!
# Continuous bounded tests control the full L1 mass of a continuous density
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
variable {X : Type} {g : X → ℂ}

def phase (g : X → ℂ) (ε : ℝ) (x : X) := conj (g x) / ((‖g x‖ + ε:ℝ):ℂ)

lemma phase_cont [TopologicalSpace X] (h : Continuous g) {ε : ℝ} (p : 0 < ε) : Continuous (phase g ε) :=
  (Complex.continuous_conj.comp h).div (Complex.continuous_ofReal.comp (h.norm.add continuous_const))
    fun x => Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))

lemma phase_bound (g : X → ℂ) {ε : ℝ} (p : 0 < ε) (x : X) : ‖phase g ε x‖ ≤ 1 := by
  rw [phase,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).mpr (by linarith)

lemma phase_loss (g : X → ℂ) {ε : ℝ} (p : 0 < ε) (x : X) :
    ‖g x‖ - ε ≤ (phase g ε x * g x).re := by
  rw [phase,div_mul_eq_mul_div,Complex.conj_mul',← Complex.ofReal_pow,
    ← Complex.ofReal_div,Complex.ofReal_re]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ε]

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem dual {b : ℝ} (h : Continuous g)
    (test : ∀ f : X → ℂ, Continuous f → (∀ x, ‖f x‖ ≤ 1) →
      ‖∫ x, f x * g x ∂μ‖ ≤ b) : (∫ x, ‖g x‖ ∂μ) ≤ b := by
  by_contra! u
  let ε := ((∫ x, ‖g x‖ ∂μ) - b)/2
  have p : 0 < ε := half_pos (sub_pos.mpr u)
  have a : Integrable (fun x => phase g ε x * g x) μ :=
    ((phase_cont h p).mul h).integrable_of_hasCompactSupport (.of_compactSpace _)
  have r : Integrable (fun x => ‖g x‖) μ := h.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have w := (integral_mono (r.sub (integrable_const ε)) a.re (phase_loss g p))
  change (∫ x, ‖g x‖ - ε ∂μ) ≤ ∫ x, (phase g ε x * g x).re ∂μ at w
  erw [integral_sub r (integrable_const _),integral_const,probReal_univ,one_smul,
    Complex.reCLM.integral_comp_comm a] at w
  have j := w.trans ((Complex.re_le_norm _).trans (test _ (phase_cont h p) (phase_bound g p)))
  dsimp only [ε] at j
  linarith

#print axioms phase_cont
#print axioms phase_bound
#print axioms phase_loss
#print axioms dual
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
