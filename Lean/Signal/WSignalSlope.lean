import WSignalConvex
/-!
# Strict decrease at every earlier positive date with one common bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal

variable {G : ℝ → ℝ} {u t γ : ℝ}

theorem before (f : ConvexOn ℝ interval G) (a : AnalyticOnNhd ℝ G interval)
    (e : 0 < γ) (t₀ : 0 < t) (h : t ≤ u) (l : u < 1/2)
    (g : γ ≤ G (u-1/2) - G 0) :
    γ ≤ G (t-1/2) - G 0 ∧ deriv G (t-1/2) < -2*γ := by
  have m : 0 ∈ interval := by norm_num [interval]
  have x : t-1/2 ∈ interval := ⟨by linarith,by linarith⟩
  have d := f.le_left_of_right_le'' x m (show t-1/2 ≤ u-1/2 by linarith)
    (sub_neg.mpr l) (by linarith)
  have b := f.deriv_le_slope x m (by linarith) (a _ x).differentiableAt
  refine ⟨by linarith, b.trans_lt ?_⟩
  rw [slope_def_field,div_lt_iff₀ (by linarith)]
  nlinarith only [g,d,mul_pos e t₀]

#print axioms before
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
