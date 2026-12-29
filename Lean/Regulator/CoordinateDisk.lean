import CoordinateJet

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

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)


def Exact (t : ℝ) (F : Series Axis) :=
  ∀ (u : Angular.R) (hu : Box u),
    evaluate (unitPoint u hu) F = t⁻¹ • ((φ (t • u) j:ℂ) - t • (u j:ℂ))

lemma one_disk (a : Tangent φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ F, ‖F‖ ≤ K*t ∧ Exact φ j t F := by
  obtain ⟨g,z,d⟩ := component_jet φ j a
  obtain ⟨R,p,f⟩ := YMCS.LocalTaylor.small_cube g z one_pos
  obtain ⟨F,h,w⟩ := f R p.le le_rfl
  refine ⟨(R^2)⁻¹,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)]
    with t ht b
  have s : 0 < t := ht
  have v := div_pos s p
  have e := (div_le_one p).mpr b.le
  let W := RowSubstitution.w (fun _ : Axis => ()) (le_refl (0:ℝ)) {()}
  refine ⟨t⁻¹ • dilate (t/R) (fromDegree 2 F),?_,?_⟩
  · have y := dilate_cost v.le e W F 2
    unfold W at y
    rw [flat,flat] at y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s)]
    refine (mul_le_mul_of_nonneg_left (y.trans (mul_le_mul_of_nonneg_left h
      (sq_nonneg _))) (inv_pos.mpr s).le).trans_eq ?_
    field_simp
  intro u hu
  rw [map_smul,tail_read w g z u hu v.le e,div_mul_cancel₀ t p.ne',d]
  rfl

structure ErrorRows (φ : Angular.R → Angular.R) (K t : ℝ) (F : Axis → Series Axis) : Prop where
  paid : ∀ j, ‖F j‖ ≤ K*t
  read : ∀ j, Exact φ j t (F j)

theorem disk (a : Tangent φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ F, ErrorRows φ K t F := by
  choose K b v using fun j => one_disk φ j a
  obtain ⟨j,_,g⟩ := exists_max_image univ K univ_nonempty
  refine ⟨K j,b j,?_⟩
  filter_upwards [eventually_all.mpr v,self_mem_nhdsWithin] with t q p
  choose F w h using q
  exact ⟨F,fun i => (w i).trans (mul_le_mul_of_nonneg_right (g i (mem_univ _))
    (le_of_lt p)),h⟩

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
