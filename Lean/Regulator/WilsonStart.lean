import WilsonValue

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


def startAt (b ρ : ℝ) (G : Dens M) (x : Site M) := (ρ^2)⁻¹ • dilate (ρ/b) (G x)

theorem start_small {G : Dens M} (p : 0 < b) (u : 0 < ρ) (w : ρ ≤ b)
    (g : pays h.le R G)
    (q : ∀ v, Box v → SeriesGradient.total G v = (Torus.energy (lift (atField b v)):ℂ))
    (c : R / b^5 ≤ K) (z : 0 < β) :
    Carries h K ρ ρ β (fun U => β * Torus.energy U) (startAt b ρ G) := by
  have t := div_pos u p
  have e := (div_le_one p).mpr w
  constructor
  · filter_upwards [boxes] with v hv
    have y : atField b ((ρ/b) • v) = atField ρ v := by
      rw [atField,atField,map_smul,smul_smul,mul_div_cancel₀ _ p.ne']
    have d : Box ((ρ/b) • v) := Degrees.inside _ hv (by rwa [abs_of_pos t])
    have k := q _ d
    rw [SeriesGradient.total,y] at k
    simp only [SeriesGradient.total,startAt,radial_real t e _ v hv,← mul_sum,k,
      normalized,normalizedAction,mul_div_cancel_left₀ _ z.ne',Complex.real_smul,Complex.ofReal_mul]
  intro x
  rw [tail,startAt,cutoff_smul,cutoff_dilate t e,scaleCost,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((dilate_cost t.le e _ _ _).trans
    (mul_le_mul_of_nonneg_left (g x) (by positivity))) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right c (by positivity))
  field_simp

theorem start_uniform (h : 0 < r) :
    ∃ b R : ℝ, 0 < b ∧
      ∀ K, R ≤ K → ∀ ρ, 0 < ρ → ρ ≤ b → ∀ (M : Shape) (β : ℝ), 0 < β →
        ∃ G, Carries h K ρ ρ β (fun U : Field M => β * Torus.energy U) G := by
  have a : (0:ℝ) < 1/128 := by norm_num
  obtain ⟨b,p,T,g⟩ := recipe a
  refine ⟨b,3*facePrice r (1/128)/b^5,p,?_⟩
  intro K k ρ u w N β z
  obtain ⟨G,c,q⟩ := initial_raw h.le N g a le_rfl
  exact ⟨_,start_small h p u w c q k z⟩

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
