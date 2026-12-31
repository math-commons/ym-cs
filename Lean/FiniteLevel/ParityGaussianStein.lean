import ParityGaussianTilt
/-!
# Integration by parts for polynomials of the standard Gaussian

Differentiate the reflection identity as a finite sum of products.
Integrating out the second copy pairs a derivative with the chosen
direction by the unit covariance identity.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
variable {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier (gaussian_inner)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma Poly.direction {f : E → ℝ} (h : Poly f) (a : E) :
    Poly (fun z => fderiv ℝ f z a) := by
  induction h with
  | const c => simpa using (Poly.const (E:=E) 0)
  | lin L =>
    simp only [L.hasFDerivAt.fderiv]
    exact Poly.const _
  | add p q u v =>
    simp only [fderiv_fun_add (p.diff _) (q.diff _),_root_.add_apply]
    exact u.add v
  | mul p q u v =>
    simp only [fderiv_fun_mul (p.diff _) (q.diff _),_root_.add_apply,_root_.smul_apply,
      smul_eq_mul]
    exact (p.mul v).add (q.mul u)

theorem variation_mean (f : E → ℝ) (a x : E) :
    (∫ y, variation f a (WithLp.toLp 2 (x,y)) ∂stdGaussian E) =
      fderiv ℝ f x a - f x * ⟪a,x⟫ := by
  let D := fderiv ℝ f x
  have p : Poly (fun y => D y * ⟪a,y⟫) := (Poly.lin D).mul (Poly.lin (innerSL ℝ a))
  change (∫ y, D y * ⟪a,y⟫ - f x * ⟪a,x⟫ ∂stdGaussian E) = _
  rw [integral_sub (p.integrable _) (integrable_const _)]
  have h := gaussian_inner ((InnerProductSpace.toDual ℝ E).symm D) a
  simp only [InnerProductSpace.toDual_symm_apply] at h
  rw [h]
  simp [D]

theorem stein {f : E → ℝ} (h : Poly f) (a : E) :
    (∫ z, f z * ⟪a,z⟫ ∂stdGaussian E) = ∫ z, fderiv ℝ f z a ∂stdGaussian E := by
  letI : MeasurableSpace (Twin E) := borel _
  letI : BorelSpace (Twin E) := ⟨rfl⟩
  obtain ⟨p,d⟩ := (separated_tilt h a).derivative_integral (stdGaussian (Twin E))
    (derivative_tilt h a)
  have zero : (fun t => ∫ z, tilted f a t z ∂stdGaussian (Twin E)) = fun _ => 0 :=
    funext fun t => mixed_zero t a h
  rw [zero] at d
  have k := d.unique (hasDerivAt_const _ _)
  rw [integrate_high p.continuous (p.integrable _)] at k
  simp only [variation_mean] at k
  have q : Poly (fun z => f z * ⟪a,z⟫) := h.mul (Poly.lin (innerSL ℝ a))
  rw [integral_sub ((h.direction a).integrable _) (q.integrable _)] at k
  exact (sub_eq_zero.mp k).symm

#print axioms Poly.direction
#print axioms variation_mean
#print axioms stein
end YMCS.Curvature.Block.Matching
end
