import LoopStepGain
/-!
# Summing the two transverse directions and absorbing the mixed energy term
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

namespace Band
open Real
lemma mixed_young {x C v : ℝ} (a : 0 ≤ x) (p : 0 ≤ v) :
    C*√(x*(v+1)) ≤ v/2 + (1+C^2*x)/2 := by
  rw [Real.sqrt_mul a]
  have z := sq_nonneg (C*√x-√(v+1))
  rw [sub_sq,mul_pow,Real.sq_sqrt a,Real.sq_sqrt (by linarith : 0 ≤ v+1)] at z
  linarith only [z]

lemma joint {x x' y y' e b c : ℝ} (h : x' ≤ y+e+2*b) (k : y' ≤ x+e+2*c) :
    (x'+y')-(x+y) ≤ 2*(e+b+c) := by linarith only [h,k]

lemma rising {x x' y y' z a : ℝ} (h : x'+y'-(x+y) ≤ z)
    (p : y ≤ y' + a) : x'-x ≤ z+a := by linarith only [h,p]

theorem recursive {x y v q C B : ℝ} (t : 0 ≤ v) (p : 0 ≤ q)
    (k : B + (1+C^2*q)/2 ≤ y)
    (g : x ≤ max v (B+C*√(q*(v+1)))) :
    x ≤ max v (v/2 + y) := by
  exact g.trans <| max_le (le_max_left _ _)
    ((show B+C*√(q*(v+1)) ≤ v/2+y by linarith only [mixed_young (C:=C) p t,k]).trans (le_max_right _ _))

end Band

end Step

#print axioms Step.Band.mixed_young
#print axioms Step.Band.joint
#print axioms Step.Band.rising
#print axioms Step.Band.recursive

end YMCS.Torus.WilsonLoop.Time
