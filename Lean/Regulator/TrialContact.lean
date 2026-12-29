import TrialAxes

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

variable (ht : 0 < τ)

lemma trial_scale (b : ℝ) :
    (trial B (ρ*b) η u x:ℂ) = (ρ^2)⁻¹ • (trial B b η (ρ • u) (ρ • x):ℂ) := by
  have a : atField b (ρ • u) = atField (ρ*b) u := by
    rw [atField,map_smul,smul_smul,mul_comm,atField]
  rw [trial,trial,view,view,high_scale,a,Complex.real_smul,← Complex.ofReal_mul,mul_pow]
  congr 1
  ring

lemma line_tends {I : Type} [Fintype I] (a : I → ℝ) :
    Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 0) := by
  simpa using! (continuous_id.smul (continuous_const (y := a))).tendsto (0:ℝ)

lemma scaled_punctured (s : 0 < ρ) :
    Tendsto (fun t : ℝ => t/ρ) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}:Set ℝ)ᶜ)
      (a := (0:ℝ)) tendsto_id).div_const ρ
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_ne_zero ht s.ne'

theorem trial_error (hu : Box u) (hx : Box x)
    (d : TrialIdentity B P U θ η) (k : ∀ y, Starts 3 (U y)) :
    Tendsto (fun t : ℝ => ((trial B θ η (t • u) (t • x):ℂ) - lowAt P (t • u) (t • x))/(t:ℂ)^2)
      (𝓝[≠] 0) (𝓝 0) := by
  have g := Degrees.inside _ (box_arg u x hu hx) (x := 1/4) (by norm_num)
  have z := (line_tends u).prodMk_nhds (line_tends x)
  refine (total_error _ g k).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (z.eventually d)] with t j
  change combinedAt P U (t • u) (t • x) = _ at j
  rw [combinedAt,argument_scale,smul_comm (1/4:ℝ) t] at j
  rw [← j,add_sub_cancel_left]

include s e in
theorem undo_scale
    (k : Tendsto (fun t : ℝ => ((trial B (ρ*b) η (t • u) (t • x):ℂ) -
      lowAt (adjusted P L ρ) (t • u) (t • x))/(t:ℂ)^2) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ => ((trial B b η (t • u) (t • x):ℂ) -
      lowAt P (t • u) (t • x))/(t:ℂ)^2) (𝓝[≠] 0) (𝓝 0) := by
  have y := scaled_punctured s
  have z := (tendsto_nhdsWithin_iff.mp y).1
  refine (k.comp y).congr' ?_
  filter_upwards [z.eventually ((line_tends u).eventually boxes),
    z.eventually ((line_tends x).eventually boxes)] with t h₁ h₂
  simp only [Function.comp_apply]
  rw [trial_scale,low_scale P _ _ s e L h₁ h₂,smul_smul,smul_smul,mul_div_cancel₀ _ s.ne',
    ← smul_sub,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_div]
  have q : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s.ne'
  field_simp

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
