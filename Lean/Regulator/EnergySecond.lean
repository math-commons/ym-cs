import MotionGerm
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}


open HighRay
variable {z : ℝ} (G₀ : Series (Letter l M)) (c₀ : ℂ) (ht : 0 < t)
  (hu : Box u) (hx : Box x)
  (ge : energyGerm F t (HighForm.root W.symm) z u G₀ c₀)

def freeTerm (z : ℝ) (x : Slot l M → ℝ) := z^2 * ‖vector x‖^2 / 2

include ge in
lemma gaussian_second : Tendsto (fun b : ℝ =>
    (HighRay.along u x G₀ b - HighRay.along u x G₀ 0)/(b:ℂ)^2) (𝓝[≠] 0)
      (𝓝 (((t^2)⁻¹ * freeTerm z x:ℝ):ℂ)) := by
  have a := (W.second (offset W z (vector x).ofLp)).const_mul ((t^2)⁻¹/2)
  rw [form_square,show (t^2)⁻¹ / 2 * (z^2 * ‖(WithLp.toLp 2 (vector x).ofLp : Space2 l M)‖^2) =
      (t^2)⁻¹ * freeTerm z x by unfold freeTerm; ring] at a
  have p : Tendsto (fun b : ℝ => b • x) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.smul (continuous_const (y := x))).tendsto (0:ℝ)
  have f := p.eventually ge
  have y := f.self_of_nhds
  rw [injection_scale,zero_smul,zero_smul] at y
  refine ((Complex.continuous_ofReal.tendsto _).comp a).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds f] with b h
  rw [injection_scale] at h
  rw [Function.comp_apply,HighRay.along,HighRay.along,h,zero_smul,y]
  change ((((t^2)⁻¹/2)*(2*(F (b • injection (HighForm.root W.symm) z x) - F 0)/b^2):ℝ):ℂ) = _
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

include hu hx ge in
theorem deleted :
    evaluateReal (TwoFields.strip 2 G₀) (Sum.elim x u) =
    evaluateReal G₀ (Sum.elim x u) - evaluateReal G₀ (Sum.elim 0 u) -
      (((t^2)⁻¹ * freeTerm z x:ℝ):ℂ) := by
  simpa only [HighRay.along,zero_smul,one_smul] using
    HighRay.subtract u x G₀ hu hx (gaussian_second W u x G₀ c₀ ge)

include ge ht hu in
theorem physical_price :
    ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ),
      evaluateReal ((-(t^2)) • TwoFields.strip 2 G₀) (Sum.elim x u) =
        ((-(F (injection (HighForm.root W.symm) z x) - F 0 - freeTerm z x):ℝ):ℂ) := by
  have a := Eventually.self_of_nhds ge
  have e : injection (HighForm.root W.symm) z 0 = 0 := by
    rw [injection,show (vector 0 : Space2 l M) = 0 from rfl,map_zero,smul_zero]
  rw [e] at a
  filter_upwards [ge,boxes] with v y hv
  rw [eval_eq _ _ (both u v hu hv),map_smul,← eval_eq,deleted W u v G₀ c₀ hu hv ge,y,a,
    Complex.real_smul]
  simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_inv,
    Complex.ofReal_pow]
  have d := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
