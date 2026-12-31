import ParityGaussianReflection
/-!
# Differentiating a finite Gaussian polynomial average

A polynomial of a scalar parameter and a Gaussian vector separates
into a finite sum. Integrability of every derivative follows directly.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Poly.diff {f : E → ℝ} (h : Poly f) : Differentiable ℝ f := by
  induction h with
  | const => exact differentiable_const _
  | lin L => exact L.differentiable
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

lemma Separated.derivative {u : ℝ → E → ℝ} (a : Separated u) :
    ∃ v : E → ℝ, Poly v ∧ ∀ z, HasDerivAt (fun t => u t z) (v z) 0 := by
  induction a with
  | @atom f g p q =>
    exact ⟨_,(Poly.const (deriv f 0)).mul q,fun z => (p.diff 0).hasDerivAt.mul_const (g z)⟩
  | add _ _ a b =>
    obtain ⟨v,p,d⟩ := a
    obtain ⟨w,q,e⟩ := b
    exact ⟨_,p.add q,fun z => (d z).add (e z)⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem Separated.derivative_integral {u : ℝ → E → ℝ} (a : Separated u)
    (μ : Measure E) [IsGaussian μ] {v : E → ℝ}
    (d : ∀ z, HasDerivAt (fun t => u t z) (v z) 0) :
    Poly v ∧ HasDerivAt (fun t => ∫ z, u t z ∂μ) (∫ z, v z ∂μ) 0 := by
  induction a generalizing v with
  | @atom f g p q =>
    have h : v = fun z => deriv f 0 * g z := funext fun z =>
      (d z).unique ((p.diff 0).hasDerivAt.mul_const (g z))
    rw [h]
    refine ⟨(Poly.const _).mul q,?_⟩
    simp only [integral_const_mul]
    exact (p.diff 0).hasDerivAt.mul_const _
  | add i j a b =>
    obtain ⟨x,p,e⟩ := i.derivative
    obtain ⟨y,q,f⟩ := j.derivative
    have h : v = fun z => x z + y z := funext fun z => (d z).unique ((e z).add (f z))
    rw [h]
    refine ⟨p.add q,?_⟩
    simp only [integral_add ((i.right _).integrable μ) ((j.right _).integrable μ),
      integral_add (p.integrable μ) (q.integrable μ)]
    exact (a e).2.add (b f).2

#print axioms Poly.diff
#print axioms Separated.derivative_integral
end YMCS.Curvature.Block.Matching
end
