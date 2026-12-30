import WSignalBand
/-!
# A positive change from the midpoint forces strictly negative signed energies
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal

variable {c γ B t : ℝ} {μ : FiniteMeasure ℝ} {G : ℝ → ℝ}

theorem directed (a : 0 < c) (e : 0 < γ) (g : 0 < B)
    (lo : c ≤ t) (hi : t ≤ 1/2)
    (p : Laplace μ G)
    (y : G 0 ≤ B) (z : G (c/2-1/2) ≤ B) (h : γ ≤ G (t-1/2) - G 0) :
    minimum c γ B ≤ mass μ (bottom γ B) (top c γ B) := by
  have r := bottom_pos e g
  have w := r.trans (top_gt (γ:=γ) (B:=B) a)
  have i := integrated r w a lo hi p
  rw [bottom_identity e g] at i
  have d := (mul_le_mul_of_nonneg_left z (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (top_discount a e g) g.le)
  rw [fraction_mul g] at d
  rw [minimum,div_le_iff₀ (by positivity)]
  linarith only [i,h,d,mul_le_mul_of_nonneg_left y (fraction_pos e g).le,
    fraction_mul (γ:=γ) g]

#print axioms directed
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
