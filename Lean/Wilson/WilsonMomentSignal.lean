import WilsonMomentAnalytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-!
# Strict dynamical signal iff the spectrum has weight outside the stationary sector
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}
open ProbabilityTheory
variable {ε : ℝ}
variable {H : ℝ → ℝ} {z : ℂ}


def wave (t : ℝ) (x : Band) := Real.cosh (Real.log x.val * t)

lemma wave_strict (x : Band) (p : 0 < x.val) (h : |s| < |t|) :
    wave s x ≤ wave t x ∧ (wave s x = wave t x ↔ x.val = 1) := by
  rcases x.2.2.eq_or_lt with r|r
  · simp [wave,r]
  have d : wave s x < wave t x := by
    rw [wave,wave,Real.cosh_lt_cosh,abs_mul,abs_mul]
    exact mul_lt_mul_of_pos_left h (abs_pos.mpr (Real.log_neg p r).ne)
  exact ⟨d.le,iff_of_false d.ne r.ne⟩

theorem oscillation (p : Spectral G μ) (h : t ∈ interval) :
    Integrable (wave t) (μ:Measure Band) ∧
    (∫ x, wave t x ∂(μ:Measure Band)) = G (1/2+t)-1 := by
  have e : wave t =ᵐ[(μ:Measure Band)] (fun x : Band => (x.val^t + x.val^(-t))/2) := by
    filter_upwards [p.positive] with x hx
    rw [wave,Real.cosh_eq,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hx,mul_neg]
  have d := p.moments t h.1
  have f := p.moments (-t) (by linarith [h.2])
  refine ⟨(((d.add f).div_const 2).congr e.symm),?_⟩
  have r := p.read (1/2+t) ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [show 1/2+t-1/2 = t by ring,show 1/2-(1/2+t) = -t by ring] at r
  rw [integral_congr_ae e,integral_div,integral_add d f]
  unfold heat at r
  linarith only [r]

theorem signal (p : Spectral G μ) (a : s ∈ interval) (b : t ∈ interval)
    (h : |s| < |t|) :
    G (1/2+s) ≤ G (1/2+t) ∧
      (G (1/2+s) = G (1/2+t) ↔ ∀ᵐ x ∂(μ:Measure Band), x.val = 1) := by
  obtain ⟨d,r⟩ := oscillation p a
  obtain ⟨f,g⟩ := oscillation p b
  have v : wave s ≤ᵐ[(μ:Measure Band)] wave t :=
    p.positive.mono (fun x hx => (wave_strict x hx h).1)
  have z := integral_eq_iff_of_ae_le d f v
  rw [r,g,sub_left_inj] at z
  refine ⟨by linarith only [integral_mono_ae d f v,r,g],z.trans ?_⟩
  exact eventually_congr (p.positive.mono (fun x hx => (wave_strict x hx h).2))

#print axioms wave_strict
#print axioms oscillation
#print axioms signal
end YMCS.Torus.WilsonLoop.Profile.Quadrature
