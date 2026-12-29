import WilsonSpacePacketSquare
/-!
# Convergence in square norm and of the integrated diagonal
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked

open scoped ENNReal
variable {s t θ : ℝ} {p q S : ℕ} {v : ℤ → ℝ}

open Time
variable {N : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N i)}
    {k : ℕ} {W : ℕ → ℕ → ℝ → ℂ} (r : MatrixLimit N b k C θ W)


include r

theorem square_converges (p q : ℕ) (lt : θ < 1) :
    Tendsto (fun i => ∫ x, ‖slots N b k C p q i x - block W p q x‖^2 ∂both)
      atTop (𝓝 0) := by
  rw [← integral_zero (μ:=both) (G:=ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ (square_difference r p q)
    (((int_budget lt).mul_prod (int_budget lt)).const_mul 4) ?_
  · exact Eventually.of_forall fun i =>
      (((slots_measurable N b k C p q i).aestronglyMeasurable.sub
        (block_measurable r p q)).norm.pow 2)
  filter_upwards [tends_slots_ae r p q] with x h
  simpa using ((h.sub_const (block W p q x)).norm.pow 2)

theorem trace_converges (p q : ℕ) (lt : θ < 1) :
    Tendsto (fun i => ∫ t, slots N b k C p q i (t,t) ∂clock)
      atTop (𝓝 (∫ t, W p q t - 1 ∂clock)) := by
  refine tendsto_integral_filter_of_dominated_convergence (budget θ) ?_ ?_ (int_budget lt) ?_
  · exact Eventually.of_forall fun i =>
      ((slots_measurable N b k C p q i).comp
        (measurable_id.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [slots_budget r p q] with i h
    filter_upwards [clock_ae] with t a
    exact h t a t a
  filter_upwards [clock_ae] with t h
  simpa only [block,show (t+t)/2=t by ring] using tends_slots r p q h h

#print axioms square_converges
#print axioms trace_converges
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
