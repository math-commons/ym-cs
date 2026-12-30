import WilsonArrayLaw
/-!
# Exponential comparison on an open negative interval and its complement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal

variable {r w c t γ B : ℝ}
    (inner : 0 < r) (outer : 0 < w)
    (a : 0 < c) (lo : c ≤ t) (hi : t ≤ 1/2)

include inner outer a lo hi in
theorem bracket (x : ℝ) :
    Real.exp ((t-1/2)*x) ≤ Real.exp (r/2) +
      Real.exp (-w*c/2) * Real.exp ((c/2 - 1/2)*x) +
      (Set.Ioo (-w) (-r)).indicator (fun _ => Real.exp (w/2)) x := by
  have mid : 0 ≤ (Set.Ioo (-w) (-r)).indicator (fun _ => Real.exp (w/2)) x :=
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  rcases le_or_gt x (-w) with y|y
  · refine le_trans ?_ ((le_add_of_nonneg_left (Real.exp_pos _).le).trans
      (le_add_of_nonneg_right mid))
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonpos_right lo (show x ≤ 0 by linarith only [y,outer]),
      mul_le_mul_of_nonneg_right y a.le]
  rcases le_or_gt (-r) x with z|z
  · refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right mid))
    rw [Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonpos_left z (sub_nonpos.mpr hi),
      mul_nonneg (a.le.trans lo) inner.le]
  rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨y,z⟩)]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonpos_left y.le (sub_nonpos.mpr hi),
    mul_nonneg (a.le.trans lo) outer.le]

#print axioms bracket
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
