import CapTests

/-!
# The exact unconstrained output law as a product of single-link rotations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.Torus.Vacuum.Slice YMCS.Torus.Prediction Angular
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos, kernel → noiseKernel
open ProbabilityTheory
open scoped ENNReal
variable {f g : Field M → ℂ} {U : Field (Cells.fine l M)}


def linkNoise (s : ℝ) := Angular.weighted (ENNReal.ofReal (noiseNorm s)⁻¹) haar (YMCS.Torus.Vacuum.Slice.factor s)

lemma noise_prob (s : ℝ) : IsProbabilityMeasure (linkNoise s) := by
  have p := noiseNorm_pos s
  have i : Integrable _ haar := (cont_factor s).integrable_of_hasCompactSupport (.of_compactSpace _)
  constructor
  rw [linkNoise,weighted_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun _ => (exp_pos _).le)]
  change ENNReal.ofReal (noiseNorm s)⁻¹ * ENNReal.ofReal (noiseNorm s) = 1
  rw [← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ p.ne',ENNReal.ofReal_one]

def noiseLaw (M : Shape) (s : ℝ) := Measure.pi (fun _ : Site M × Axis => linkNoise s)

lemma noise_law (M : Shape) (s : ℝ) (f : Field M → ℂ) :
    (∫ V, f V ∂noiseLaw M s) =
      ∫ V, (std s V / noiseNorm s ^ Fintype.card (Site M × Axis)) • f V ∂prior M := by
  have p := noiseNorm_pos s
  have i : Integrable _ haar := (cont_factor s).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [noiseLaw,linkNoise,weighted_pi _ _ ENNReal.ofReal_ne_top i (fun _ => (exp_pos _).le)]
  erw [evaluate_weighted _ (cont_std (M:=M) s).measurable
      (fun V => prod_nonneg fun _ _ => (exp_pos _).le)]
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),← integral_smul]
  simp only [Torus.prior,std,smul_smul,inv_pow,div_eq_inv_mul]

def averaged (s : ℝ) (f : Field M → ℂ) (W : Field M) :=
  ∫ V, f (V*W) ∂noiseLaw M s

lemma noise_eval (s : ℝ) (c : Continuous f) (U : Field (Cells.fine l M)) :
    averaged s f (Vacuum.predict l M U) = ∫ V, noiseKernel l M s U V • f V ∂prior M := by
  let W := Vacuum.predict l M U
  letI := right_haar
  have h : MeasurePreserving (fun V => V * W⁻¹) (prior M) (prior M) := by
    unfold Torus.prior
    exact measurePreserving_mul_right _ _
  let w (V : Field M) := (std s V / noiseNorm s ^ Fintype.card (Site M × Axis)) • f (V*W)
  have m : Continuous w := ((cont_std s).div_const _).smul
    (c.comp (continuous_id.mul continuous_const))
  have e := integral_map h.measurable.aemeasurable
    (m.measurable.aestronglyMeasurable (μ:=Measure.map (fun V => V * W⁻¹) (prior M)))
  rw [h.map_eq] at e
  rw [averaged,noise_law]
  change (∫ V, w V ∂prior M) = _
  rw [e]
  simp only [w,inv_mul_cancel_right,noiseKernel,W]

lemma noisy_probe (hs : 0 ≤ s) (c : Continuous f) (I : Laws (Cells.fine l M)) :
    (I.out (Cut.whole l M) hs).normalizedProbe f =
      I.normalizedProbe (fun U => averaged s f (Vacuum.predict l M U)) := by
  have a := (Cut.whole l M).joint hs I.ia
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have i := a.bdd_mul (c.comp continuous_snd).aestronglyMeasurable
    (ae_of_all _ fun U => b U.2 (Set.mem_univ _))
  have t : (I.out (Cut.whole l M) hs).trace = I.trace := Cut.exact hs I.ia
  rw [Laws.normalizedProbe,t,Laws.normalizedProbe]
  congr 1
  simp only [Laws.probe,Laws.out,Cut.applyK,← integral_const_mul]
  rw [integral_integral_swap]
  case hf => exact i.swap
  apply integral_congr_ae
  filter_upwards with U
  rw [noise_eval s c U,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with V
  simp only [Cut.K,Cut.whole,mul_one,Complex.real_smul]
  ring

lemma noise_field_prob (M : Shape) (s : ℝ) : IsProbabilityMeasure (noiseLaw M s) := by
  letI := noise_prob s
  unfold noiseLaw
  infer_instance

lemma average_sub (s : ℝ) (c : Continuous f) (z : ℂ) (W : Field M) :
    averaged s (fun U => f U - z) W = averaged s f W - z := by
  letI := noise_field_prob M s
  have i : Integrable (fun V => f (V*W)) (noiseLaw M s) :=
    (c.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [averaged,integral_sub i (integrable_const _)]
  simp [averaged]

#print axioms noise_prob
#print axioms noise_law
#print axioms noise_eval
#print axioms noisy_probe
#print axioms noise_field_prob
#print axioms average_sub

end YMCS.Marked.XJ.Match.Compatible
