import ParityMeshSlope
/-!
# Matching of the full Wilson line to the centered comparison

The geometry factor m is fixed before the mesh limit. The estimates
hold for every internal and external mode, including the ultraviolet
part of the Brillouin cube.
-/
set_option autoImplicit false
noncomputable section
open Finset Real MeasureTheory Filter
open scoped Classical ComplexConjugate Topology
namespace YMCS.Curvature.Block.Wilson.Quadrature
open YMCS.Terminal.Band hiding volume
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}
open Differences

lemma error_split (L : ℕ+) (n : ℕ) :
    axialValue (L:=L) difference n = weighted (L:=L) loss n +
      (meanSlope L - SlopeSign.slope) * weighted (L:=L) filters n := by
  rw [exact_difference,weighted_linear,show (loss (L:=L)) =
    (fun k => fermion k - meanSlope L * filters k) from rfl,weighted_linear]
  ring

theorem matching_bound (m : ℕ+) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (L : ℕ+) (n : ℕ), L.val = 8*m.val*n →
      |(n:ℝ)^2 * axialValue (L:=L) difference n| ≤
        A / L + |meanSlope L - SlopeSign.slope| * B := by
  obtain ⟨A,a,h⟩ := loss_cost m
  obtain ⟨B,b,k⟩ := filters_cost m
  refine ⟨A,B,a,b,fun L n e => ?_⟩
  have p : (0:ℝ) < L := by positivity
  have t : (n:ℝ) ≤ L := by
    exact_mod_cast (show n ≤ L.val from e.symm ▸ Nat.le_mul_of_pos_left n (by positivity))
  have c := pow_le_pow_left₀ (by positivity) t 2
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),error_split]
  refine (mul_le_mul c (abs_add_le _ _) (abs_nonneg _) (sq_nonneg _)).trans ?_
  rw [abs_mul,mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (h L n e) (sq_nonneg _)).trans ?_
    exact (by field_simp : (L:ℝ)^2 * (A / (L:ℝ)^3) = A / L).le
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (k L n e) (sq_nonneg _)).trans ?_
  exact (by field_simp : (L:ℝ)^2 * (B / (L:ℝ)^2) = B).le

theorem matching_limit (m : ℕ+) {M : ℕ → ℕ+} {n : ℕ → ℕ}
    (t : Tendsto (fun j => (M j).val) atTop atTop)
    (e : ∀ j, (M j).val = 8*m.val*n j) :
    Tendsto (fun j => (n j:ℝ)^2 * axialValue (L:=M j) difference (n j)) atTop (𝓝 0) := by
  obtain ⟨A,B,_,_,g⟩ := matching_bound m
  have b := slope_limit t (fun j => by rw [e]; exact ((show Even (8:ℕ) by decide).mul_right _).mul_right _)
  have h : Tendsto (fun j => A / (M j:ℝ) + |meanSlope (M j) - SlopeSign.slope| * B)
      atTop (𝓝 0) := by
    have u : Tendsto (fun j => A / (M j:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp t)
    simpa only [sub_self,abs_zero,zero_mul,add_zero] using
      u.add ((b.sub_const SlopeSign.slope).abs.mul_const B)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun j => g _ _ (e j)) h

#print axioms matching_bound
#print axioms matching_limit
end YMCS.Curvature.Block.Wilson.Quadrature
end
