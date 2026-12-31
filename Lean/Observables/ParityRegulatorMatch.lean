import ParityMeshMaxwell
/-!
# Perturbative matching of the actual Gaussian regulator term

For each m separately, the scaled Gaussian mixed pair of the Wilson
regulator differs from the centered prediction by a term tending to
zero as the mesh is removed. This supplies the free half of the sign
estimate. The hypothesis in the final implication is interacting.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open YMCS.Curvature.Block.Clover
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {g L : ℝ} (m : ℕ+) (j : ℕ)
open YMCS.Curvature.Block.Wilson
open YMCS.Marked.FiniteLevel.MixedUV.Axial

theorem response_limit (g : ℝ) :
    Tendsto (fun j => wilsonResponse m j g - Odd.response g (count m j) (gap j)) atTop
      (𝓝 0) := by
  have t : Tendsto (count m) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ count m i; have h := large m i; unfold gap at h; omega)
      tendsto_id
  have h := Quadrature.matching_limit m (M:=sideIndex m) (n:=gap) t (fun _ => rfl)
  simp only [response_difference,mul_assoc]
  simpa only [mul_zero] using h.const_mul (g/4)

theorem uniform_maxwell : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, |maxwell m j| ≤ C := by
  obtain ⟨C,p,h⟩ := Differences.uniform_diagonal m
  exact ⟨C,p,fun i => h (sideIndex m i) (gap i) rfl⟩

theorem regulator_limit (g : ℝ) :
    Tendsto (fun j => regulatorError m j g) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := uniform_maxwell m
  have q := (response_limit m g).abs.const_mul (6*C)
  rw [abs_zero,mul_zero] at q
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ q
  intro i
  rw [regulator_line,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i) (by norm_num)) (abs_nonneg _)

theorem wilson_negative (hg : 0 < g) :
    ∀ᶠ j in atTop, wilson m j g ≤ -(3 * reserve g / 2) := by
  filter_upwards [(regulator_limit m g).eventually (ge_mem_nhds (half_pos (reserve_pos hg)))]
    with i h
  change wilson m i g - model m g i ≤ _ at h
  linarith only [model_bound m hg i,h]

theorem interacting_margin (hg : 0 < g) (hL : 0 < L)
    (h : ∃ᶠ j in atTop, interactingError m j g hL ≤ reserve g) :
    continuumOdd hL m hg ≤ -reserve g := by
  have t := (scaled_limit m hg hL).sub (regulator_limit m g)
  rw [sub_zero] at t
  apply le_of_tendsto_of_frequently t
  apply h.mono
  intro i b
  change scaled m i g hL - wilson m i g ≤ _ at b
  change scaled m i g hL - (wilson m i g - model m g i) ≤ _
  linarith only [model_bound m hg i,b]

theorem interacting_signal (hg : 0 < g) (hL : 0 < L)
    (h : ∃ᶠ j in atTop, interactingError m j g hL ≤ reserve g) :
    Signal hg (geom m hL) := by
  have a := (interacting_margin m hg hL h).trans_lt (neg_neg_of_pos (reserve_pos hg))
  exact signal_of_negative hg _ (neg_of_mul_neg_right a (pow_pos (geom m hL).distance_pos 5).le)

#print axioms response_limit
#print axioms uniform_maxwell
#print axioms regulator_limit
#print axioms wilson_negative
#print axioms interacting_margin
#print axioms interacting_signal
end YMCS.Torus.ParityClover.Grid
end
