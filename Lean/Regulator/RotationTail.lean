import RotationSlope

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


namespace Smoothing

variable {a : ℝ} {k : Axis} {T : Series Index}
    (ha : 0 < a) (he : 0 < E) (hb : 0 < b)

def ratio (a E b : ℝ) := b*E/a
def residual (a E b : ℝ) (T : Series Index) :=
  b⁻¹ • dilate (ratio a E b) (fromDegree 2 T)

def Room (a E b : ℝ) := ratio a E b ≤ 1 ∧ b⁻¹ * ratio a E b ^ 2 ≤ 1/2

include ha he in
theorem small_enough : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b ∧ Room a E b := by
  have y : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have g : Tendsto (fun b => ratio a E b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [ratio] using (y.mul_const E).div_const a
  have f : Tendsto (fun b => b*(E/a)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using y.mul_const ((E/a)^2)
  filter_upwards [self_mem_nhdsWithin,g.eventually (gt_mem_nhds one_pos),
    f.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with b hb p q
  have x : 0 < b := hb
  refine ⟨x,p.le,?_⟩
  rw [show b⁻¹ * ratio a E b ^ 2 = b*(E/a)^2 by unfold ratio; field_simp]
  exact q.le

variable (z : Room a E b)
include ha he hb z
lemma fits_ratio : 0 < ratio a E b ∧ ratio a E b ≤ 1 :=
  ⟨by unfold ratio; positivity,z.1⟩

lemma norm_tail (f : ‖T‖ ≤ 1) :
    ‖residual a E b T‖ ≤ b⁻¹ * ratio a E b ^ 2 := by
  obtain ⟨p,q⟩ := fits_ratio ha he hb z
  let W := RowSubstitution.w (fun _ : Index => ()) (le_refl (0:ℝ)) {()}
  have y := dilate_cost p.le q W T 2
  unfold W at y
  rw [flat,flat] at y
  rw [residual,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb)]
  exact mul_le_mul_of_nonneg_left (y.trans (mul_le_of_le_one_right (sq_nonneg _) f))
    (inv_pos.mpr hb).le

theorem tail_order (T : Series Index) : Starts 2 (residual a E b T) :=
  ((order_cut T 2).radial (fits_ratio ha he hb z).1.le z.1).times _

theorem tail_value (w : YMCS.LocalTaylor.Realizes (component k) a T) (v : Triple)
    (f : Box (E⁻¹ • v)) :
    evaluate (unitPoint (E⁻¹ • v) f) (residual a E b T) =
      b⁻¹ • (Angular.get (product (b • v)) k : ℂ) - (slope v k : ℂ) := by
  obtain ⟨p,q⟩ := fits_ratio ha he hb z
  rw [residual,map_smul,tail_read w (smooth k) (vanish k) _ f p.le q,
    ratio,div_mul_cancel₀ _ ha.ne',smul_smul,show b*E*E⁻¹ = b by field_simp,
    map_smul,smul_smul,show b*E*E⁻¹ = b by field_simp,derivative,smul_sub,inv_smul_smul₀ hb.ne']
  rfl

end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
