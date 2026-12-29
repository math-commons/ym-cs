import LoopStepWindTick
/-!
# Exponential floor from a relative single-step cyclic estimate
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Wind

variable {f : ℕ → ℝ} {B C β w : ℝ} {m t : ℕ}

theorem lower (u : 0 < β) (v : (m:ℝ) ≤ β) (q : 0 ≤ C)
    (z : (C*Real.exp C/β) * m ≤ 1) (b : Real.exp (-B*m) ≤ f 0)
    (g : 2*(f 0-f 1) ≤ ((1+C/β)^m-1)*f 0)
    (h : ∀ j, j+2 ≤ t → f (j+1)^2 ≤ f j*f (j+2))
    (p : f t ≤ w) :
    Real.exp (-B*m - t*((C*Real.exp C/β)*m)) ≤ w := by
  let d := (C*Real.exp C/β) * m
  have l : 0 ≤ d := by unfold d; positivity
  have y : d ≤ 1 := z
  have j := Fan.price (d:=m) (C:=1) u q (by simpa using v)
  rw [one_mul] at j
  have f0 := (Real.exp_pos _).trans_le b
  have a : (1-d/2)*f 0 ≤ f 1 := by
    have e : (1+C/β)^m-1 ≤ d := j
    linarith only [g,mul_le_mul_of_nonneg_right e f0.le]
  have r := (delay f0 h (by linarith : 0 ≤ 1-d/2) (by linarith) a).trans p
  refine le_trans ?_ r
  change Real.exp (-B*m-t*d) ≤ _
  rw [sub_eq_add_neg,Real.exp_add,← mul_neg,Real.exp_nat_mul]
  refine mul_le_mul b (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _) (by positivity) f0.le
  rw [← Real.le_log_iff_exp_le (by linarith)]
  linarith only [log_lower (x:=1-d/2) (show 0 ≤ d/2 by linarith) (by linarith) (by linarith)]

end Wind
end Step

#print axioms Step.Wind.lower

end YMCS.Torus.WilsonLoop.Time
