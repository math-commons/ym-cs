import WilsonSpaceLossArc
/-!
# Uniform decay of sampled window coefficients beyond a physical momentum cutoff
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


theorem Bump.high (f : Bump) {ε : ℝ} (e : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ N : Shape, ∀ χ : AddChar (Plane.Base N) ℂ,
      T < momentum χ → ‖f.coeff χ‖ ≤ ε := by
  obtain ⟨V,v,b⟩ := f.local_shift (half_pos e)
  obtain ⟨δ,d,l⟩ := short_chart v
  refine ⟨4/δ,by positivity,?_⟩
  intro N χ h
  have a (y : Plane.Base N) (k : 1/2 ≤ phase χ y) (m : chart N y ∈ V) :
      ‖f.coeff χ‖ ≤ ε := by
    have j := ((mul_le_mul_of_nonneg_left k (norm_nonneg _)).trans
      (f.coeff_move χ y)).trans_lt (b _ m)
    linarith only [j]
  obtain h|h := lt_max_iff.mp h
  · obtain ⟨m,q,r⟩ := short_detector χ (1,0) (Nat.cast_pos.mpr (N 0).pos) d h
    apply a _ r
    rw [step_x,axes_chart,Int.cast_zero,zero_div]
    exact l _ _ q (by simpa using d.le)
  obtain ⟨m,q,r⟩ := short_detector χ (0,1) (Nat.cast_pos.mpr (N 1).pos) d h
  apply a _ r
  rw [step_y,axes_chart,Int.cast_zero,zero_div]
  exact l _ _ (by simpa using d.le) q

#print axioms Bump.high
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
