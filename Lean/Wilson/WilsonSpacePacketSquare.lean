import WilsonSpacePacketCorners
/-!
# Uniform L² control for all sufficiently fine lattices and every limit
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


lemma as_L2 {K : ℝ × ℝ → ℂ} (h : AEStronglyMeasurable K both) (lt : θ < 1)
    (e : ∀ᵐ x ∂both, ‖K x‖ ^ 2 ≤ budget θ x.1 * budget θ x.2) :
    MemLp K 2 both := by
  rw [memLp_two_iff_integrable_sq_norm h]
  apply ((int_budget lt).mul_prod (int_budget lt)).mono' (h.norm.pow 2)
  filter_upwards [e] with x hx
  rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

include r

theorem slots_L2 (p q : ℕ) (lt : θ < 1) :
    ∀ᶠ i in atTop, MemLp (slots N b k C p q i) 2 both :=
  (square_slots r p q).mono fun i e =>
    as_L2 (slots_measurable N b k C p q i).aestronglyMeasurable lt e

theorem block_L2 (p q : ℕ) (lt : θ < 1) : MemLp (block W p q) 2 both :=
  as_L2 (block_measurable r p q) lt (square_block r p q)

theorem square_difference (p q : ℕ) :
    ∀ᶠ i in atTop, ∀ᵐ x ∂both,
      ‖‖slots N b k C p q i x - block W p q x‖ ^ 2‖ ≤ 4 * (budget θ x.1 * budget θ x.2) := by
  filter_upwards [square_slots r p q] with i h
  filter_upwards [h,square_block r p q] with x a z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [a,z,sq_nonneg (‖slots N b k C p q i x‖ - ‖block W p q x‖)]

#print axioms as_L2
#print axioms slots_L2
#print axioms block_L2
#print axioms square_difference
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
