import ParityMovingPartLimit
/-!
# Bounded real projections and moments of moving complex coefficients
-/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
namespace YMCS.Curvature.Jet
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℝ → Ω → ℝ} {x y : Ω → ℝ}

structure BoundedRay (μ : Measure Ω) (f : ℝ → Ω → ℝ) (x : Ω → ℝ) : Prop where
  measurable : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (f t) μ
  bounded : ∃ C : ℝ, ∀ᶠ t in 𝓝 0, ∀ᵐ ω ∂μ, ‖f t ω‖ ≤ C
  converges : ∀ᵐ ω ∂μ, Tendsto (fun t => f t ω) (𝓝 0) (𝓝 (x ω))

theorem BoundedRay.mul (a : BoundedRay μ f x) (b : BoundedRay μ g y) :
    BoundedRay μ (fun t ω => f t ω * g t ω) (fun ω => x ω * y ω) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [a.measurable,b.measurable] with t u v using u.mul v
  · obtain ⟨C,c⟩ := a.bounded
    obtain ⟨D,d⟩ := b.bounded
    refine ⟨C*D,?_⟩
    filter_upwards [c,d] with t u v
    filter_upwards [u,v] with ω p q
    exact (norm_mul_le _ _).trans (mul_le_mul p q (norm_nonneg _) ((norm_nonneg _).trans p))
  filter_upwards [a.converges,b.converges] with ω u v using u.mul v

theorem BoundedRay.add (a : BoundedRay μ f x) (b : BoundedRay μ g y) :
    BoundedRay μ (fun t ω => f t ω + g t ω) (fun ω => x ω + y ω) := by
  obtain ⟨C,c⟩ := a.bounded
  obtain ⟨D,d⟩ := b.bounded
  refine ⟨?_,⟨C+D,?_⟩,?_⟩
  · filter_upwards [a.measurable,b.measurable] with t u v using u.add v
  · filter_upwards [c,d] with t u v
    filter_upwards [u,v] with ω p q using (norm_add_le _ _).trans (add_le_add p q)
  filter_upwards [a.converges,b.converges] with ω u v using u.add v

variable {F G : ℝ → Ω → ℂ} {X Y : Ω → ℂ}

theorem MarkLimit.add (a : MarkLimit μ F X) (b : MarkLimit μ G Y) :
    MarkLimit μ (fun t ω => F t ω + G t ω) (fun ω => X ω + Y ω) := by
  obtain ⟨C,c⟩ := a.bounded
  obtain ⟨D,d⟩ := b.bounded
  refine ⟨?_,⟨C+D,?_⟩,?_⟩
  · filter_upwards [a.measurable,b.measurable] with t u v using u.add v
  · filter_upwards [c,d] with t u v
    filter_upwards [u,v] with ω p q using (norm_add_le _ _).trans (add_le_add p q)
  filter_upwards [a.converges,b.converges] with ω u v using u.add v

theorem MarkLimit.const (μ : Measure Ω) (z : ℂ) :
    MarkLimit μ (fun _ _ => z) (fun _ => z) :=
  ⟨Eventually.of_forall fun _ => aestronglyMeasurable_const,
    ⟨‖z‖,Eventually.of_forall fun _ => Eventually.of_forall fun _ => le_rfl⟩,
    Eventually.of_forall fun _ => tendsto_const_nhds⟩

theorem MarkLimit.real (a : MarkLimit μ F X) :
    BoundedRay μ (fun t ω => (F t ω).re) (fun ω => (X ω).re) := by
  obtain ⟨C,c⟩ := a.bounded
  refine ⟨?_,⟨C,?_⟩,?_⟩
  · filter_upwards [a.measurable] with t u using Complex.continuous_re.comp_aestronglyMeasurable u
  · filter_upwards [c] with t u
    filter_upwards [u] with ω p using (Complex.abs_re_le_norm _).trans p
  filter_upwards [a.converges] with ω u using (Complex.continuous_re.tendsto _).comp u

theorem MarkLimit.imaginary (a : MarkLimit μ F X) :
    BoundedRay μ (fun t ω => (F t ω).im) (fun ω => (X ω).im) := by
  obtain ⟨C,c⟩ := a.bounded
  refine ⟨?_,⟨C,?_⟩,?_⟩
  · filter_upwards [a.measurable] with t u using Complex.continuous_im.comp_aestronglyMeasurable u
  · filter_upwards [c] with t u
    filter_upwards [u] with ω p using (Complex.abs_im_le_norm _).trans p
  filter_upwards [a.converges] with ω u using (Complex.continuous_im.tendsto _).comp u

variable [IsFiniteMeasure μ]

theorem BoundedRay.mean (a : BoundedRay μ f x) :
    Tendsto (fun t => ∫ ω, f t ω ∂μ) (𝓝 0) (𝓝 (∫ ω, x ω ∂μ)) := by
  obtain ⟨C,c⟩ := a.bounded
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    a.measurable c (integrable_const _) a.converges

#print axioms MarkLimit.real
#print axioms MarkLimit.imaginary
#print axioms BoundedRay.mul
#print axioms BoundedRay.add
#print axioms BoundedRay.mean
end YMCS.Curvature.Jet
end
