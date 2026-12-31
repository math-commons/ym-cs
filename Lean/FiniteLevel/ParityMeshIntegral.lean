import ParityMeshCells
/-!
# Quadrature on the actual integration box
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

lemma box_finite : volume box < ⊤ := (isCompact_Icc : IsCompact box).measure_lt_top

lemma box_size : volume.real box = (2*π)^3 := by
  rw [Measure.real,box,Real.volume_Icc_pi_toReal (by intro i; linarith [pi_pos])]
  simp only [Fin.prod_univ_three]
  ring

lemma cell_finite (k : Grid L) : volume (cell k) < ⊤ :=
  (measure_mono (cell_subset k)).trans_lt box_finite

lemma card_volume (L : ℕ+) :
    (Fintype.card (Grid L):ℝ) * (2*radius L)^3 = (2*π)^3 := by
  have h : (Fintype.card (Grid L):ℝ) = (L:ℝ)^3 := by simp [Grid]; ring
  rw [h,mul_comm,← mul_pow,width]

lemma cell_cover (L : ℕ+) :
    (⋃ k : Grid L, cell k) =ᵐ[volume] box := by
  have h : (⋃ k : Grid L, cell k) ⊆ box := Set.iUnion_subset cell_subset
  have u := (measure_mono h).trans_lt box_finite
  apply ae_eq_of_subset_of_measure_ge h _ (MeasurableSet.iUnion cell_meas).nullMeasurableSet
    box_finite.ne
  rw [← ENNReal.toReal_le_toReal box_finite.ne u.ne]
  change volume.real box ≤ volume.real (⋃ k : Grid L, cell k)
  rw [box_size,measureReal_iUnion_fintype (cell_disjoint L) cell_meas
    (fun i => (cell_finite i).ne)]
  simp only [cell_size,sum_const,card_univ,nsmul_eq_mul,card_volume,le_refl]

variable {f : Triple → ℝ}

theorem split_box (L : ℕ+) (h : Continuous f) :
    (∫ x, f x ∂measureBox) = ∑ k : Grid L, ∫ x in cell k, f x := by
  have h₀ : IntegrableOn f box := h.continuousOn.integrableOn_compact isCompact_Icc
  rw [measureBox,← Measure.restrict_congr_set (cell_cover L)]
  exact integral_iUnion_fintype cell_meas (cell_disjoint L)
    (fun i => h₀.mono_set (cell_subset i))

def midpoint (f : Triple → ℝ) (L : ℕ+) :=
  (∑ k : Grid L, f (center k)) / (L:ℝ)^3

lemma weighted_midpoint (f : Triple → ℝ) (L : ℕ+) :
    (2*π)^3 * midpoint f L = ∑ k : Grid L, ∫ _x in cell k, f (center k) := by
  simp only [midpoint,setIntegral_const,smul_eq_mul,cell_size,← mul_sum]
  rw [← width L,mul_pow]
  have p : (0:ℝ) < L := by positivity
  field_simp

theorem quadrature (L : ℕ+) (h : Continuous f) {ε : ℝ}
    (u : ∀ x ∈ box, ∀ y ∈ box, dist x y ≤ radius L → dist (f x) (f y) ≤ ε) :
    |(∫ x, f x ∂measureBox) / (2*π)^3 - midpoint f L| ≤ ε := by
  have p : 0 < (2*π)^3 := by positivity
  have e (x y : ℝ) : x / (2*π)^3 - y = (x - (2*π)^3*y) / (2*π)^3 := by field_simp
  rw [e,abs_div,abs_of_pos p,div_le_iff₀ p,
    split_box L h,weighted_midpoint,← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h₀ : IntegrableOn f box := h.continuousOn.integrableOn_compact isCompact_Icc
  have a (k : Grid L) : |(∫ x in cell k, f x) - ∫ _x in cell k, f (center k)| ≤
      ε * (2*radius L)^3 := by
    rw [← integral_sub (h₀.mono_set (cell_subset k))
      (integrableOn_const (cell_finite k).ne),← Real.norm_eq_abs,← cell_size k]
    refine norm_setIntegral_le_of_norm_le_const (cell_finite k) (fun x hx => ?_)
    rw [← dist_eq_norm]
    exact u x (cell_subset k hx) (center k) (cell_subset k (center_mem k)) (cell_dist k hx)
  refine (sum_le_sum (fun k _ => a k)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm,card_volume]

#print axioms cell_cover
#print axioms split_box
#print axioms quadrature
end YMCS.Curvature.Block.Wilson.Quadrature
end
