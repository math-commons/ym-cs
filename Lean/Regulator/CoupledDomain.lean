import TranslatedHaar
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section

open Slice
variable {I : Type} [Fintype I]

omit [Fintype I] in
lemma exp_cont (B : I → SU) : Continuous (expAt B) :=
  continuous_pi fun i => (shift_cont (B i)).comp (continuous_apply i)

omit [Fintype I] in
lemma patch_restrict (B : I → SU) {S : Set (I → Triple)} (h : S ⊆ rectangle I) :
    (expAt B ⁻¹' (expAt B '' S)) ∩ rectangle I = S := by
  ext x
  constructor
  · rintro ⟨⟨y,a,e⟩,b⟩
    exact (injective B (h a) b e) ▸ a
  · exact fun p => ⟨⟨x,p,rfl⟩,h p⟩

def jac (X : I → Triple) := ∏ i, weight (X i)

/-- Coupled angular domains are allowed. Only the ambient chart must
be rectangular. Distributed Haar normalizations are kept explicit. -/
theorem change_angles (ν : Measure Triple) [ν.IsAddHaarMeasure] (B : I → SU)
    {S : Set (I → Triple)} (k : IsCompact S) (h : S ⊆ rectangle I)
    {f : (I → SU) → ℂ} (m : Measurable f) :
    (∫ z in expAt B '' S, f z ∂law I) =
    (factor ν ^ Fintype.card I) • ∫ Y in S, jac Y • f (expAt B Y) ∂angularLaw ν := by
  have a := (k.image (exp_cont B)).measurableSet
  have b := (link_product ν B).restrict_preimage a
  have d : expAt B '' S ⊆ patch B := Set.image_subset_iff.mpr fun _ y => inside B (h y)
  rw [Measure.restrict_restrict_of_subset d,weighted,Measure.restrict_smul,
    restrict_withDensity ((exp_cont B).measurable a),
    Measure.restrict_restrict ((exp_cont B).measurable a),patch_restrict B h] at b
  rw [← b.map_eq,integral_map b.measurable.aemeasurable m.aestronglyMeasurable]
  change (∫ Y, f (expAt B Y) ∂weighted (ENNReal.ofReal (factor ν)^Fintype.card I)
    ((angularLaw ν).restrict S) jac) = _
  rw [evaluate_weighted _ (w := jac)
    (by unfold jac; exact (continuous_finsetProd _ fun i _ =>
      weight_cont.comp (continuous_apply i)).measurable)
    (fun _ => prod_nonneg fun _ _ => sq_nonneg _),
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (factor_pos ν).le]

theorem linear_change (ν : Measure Triple) [ν.IsAddHaarMeasure] (B : I → SU)
    (L : (I → Triple) →ₗ[ℝ] (I → Triple)) (a : Function.Injective L)
    {S : Set (I → Triple)} (k : IsCompact S) (h : Set.MapsTo L S (rectangle I))
    {f : (I → SU) → ℂ} (m : Measurable f) :
    (∫ z in expAt B '' (L '' S), f z ∂law I) =
    (factor ν ^ Fintype.card I * |LinearMap.det L|) •
      ∫ X in S, jac (L X) • f (expAt B (L X)) ∂angularLaw ν := by
  let c := L.toContinuousLinearMap
  have l : (angularLaw (I := I) ν).IsAddHaarMeasure := by unfold angularLaw; infer_instance
  have u (x : I → Triple) (_ : x ∈ S) : HasFDerivWithinAt L c S x :=
    c.hasFDerivAt.hasFDerivWithinAt
  rw [change_angles ν B (k.image L.continuous_of_finiteDimensional) h.image_subset m,
    integral_image_eq_integral_abs_det_fderiv_smul (angularLaw ν) k.measurableSet u a.injOn,
    integral_smul,mul_smul]
  rfl

end
end YMCS.Torus.Vacuum.Angular
