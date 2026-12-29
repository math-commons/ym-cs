import HighRay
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


namespace HighRay
open TwoFields (strip strip_coeff)
variable (G₀ : Series (Letter l M)) (hu : Box u) (hx : Box x)

lemma linear (F : Series (Letter l M)) {t : ℝ} (ht : |t| ≤ 1)
    (hu : Box u) (hx : Box x) :
    along u x (G₀-F) t = along u x G₀ t - along u x F t := by
  simp only [along,eval_eq _ _ (both u _ hu (Degrees.inside x hx ht)),map_sub]

lemma fixed (t : ℝ) : along u x (G₀-strip 0 G₀) t = along u x (G₀-strip 0 G₀) 0 := by
  rw [sum,sum]
  refine tsum_congr fun n => ?_
  rw [sub_eq_add_neg,← neg_one_smul ℝ,AbsoluteSeries.add,AbsoluteSeries.scale,strip_coeff]
  by_cases e : 0 < order n
  · simp only [order] at e
    simp [e]
  simp [Nat.eq_zero_of_not_pos e]

include hu hx
lemma constant {t : ℝ} (ht : |t| ≤ 1) :
    along u x G₀ t - along u x G₀ 0 = along u x (strip 0 G₀) t := by
  have a := fixed u x G₀ t
  have z : along u x (strip 0 G₀) 0 = 0 := by
    simpa using tail u x G₀ hu hx 0 (t := 0) (by simp)
  rw [linear _ _ _ _ ht hu hx,linear _ _ _ _ (by simp) hu hx,z,sub_zero] at a
  rw [← a]; abel

lemma expansion {t : ℝ} (ht : |t| ≤ 1) :
    along u x G₀ t - along u x G₀ 0 =
      (t:ℂ) * along u x (layer G₀ 0) 1 +
      (t:ℂ)^2 * along u x (layer G₀ 1) 1 + along u x (strip 2 G₀) t := by
  have a := layer_scale u x G₀ 0 t
  have b := layer_scale u x G₀ 1 t
  rw [layer,linear _ _ _ _ ht hu hx,pow_one] at a
  rw [layer,linear _ _ _ _ ht hu hx] at b
  rw [constant u x G₀ hu hx ht,layer,layer,← a,← b]
  abel

theorem vanish :
    Jet.small 2 (along u x (strip 2 G₀)) := by
  have p : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine squeeze_zero_norm' (a := fun t : ℝ => |t| * ‖G₀‖) ?_ (by simpa using p.abs.mul_const ‖G₀‖)
  filter_upwards [p.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)),self_mem_nhdsWithin]
    with t ht ht0
  have e : t ≠ 0 := ht0
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (by positivity)]
  exact (tail u x G₀ hu hx 2 (t := t) ht.le).trans_eq (by ring)
end HighRay
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
