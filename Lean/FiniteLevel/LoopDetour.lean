import LoopSplice
/-!
# Microscopic closed detours leave a limiting spatial operator unchanged
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut

variable {W : ℕ → Shape} {β : ℕ → ℝ} {l : ℕ}
variable {C : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}


theorem Converges.close (t : Converges β l C φ P) {i j k : ℕ}
    (h : Tendsto (fun n => expectation (β n) l (C n k).value) atTop (𝓝 1))
    (a : ∀ᶠ n in atTop, ∀ U,
      ‖(C n i).value U - (C n j).value U‖^2 ≤ 2 * (1 - ((C n k).value U).re)) :
    Joint.operator P i = Joint.operator P j := by
  let f : TraceBox → ℝ := fun v =>
    ‖observe i v - observe j v‖^2 - 2 * (1 - (observe k v).re)
  have cf : Continuous f := (((observe_cont i).sub (observe_cont j)).norm.pow 2).sub
    (continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp (observe_cont k))))
  have r : ∀ᵐ v ∂(P : Measure TraceBox), (↑(max (f v) 0) : ℂ) = 0 := by
    refine t.relation (Complex.continuous_ofReal.comp (cf.max continuous_const)) ?_
    filter_upwards [a] with n p U
    simp only [f,observe_value,max_eq_right (sub_nonpos.mpr (p U)),Complex.ofReal_zero]
  apply ContinuousLinearMap.ext
  intro g
  apply Lp.ext
  filter_upwards [r,t.one_ae h,Joint.apply_ae P i g,Joint.apply_ae P j g] with v p b x y
  have o := (le_max_left (f v) 0).trans_eq (Complex.ofReal_eq_zero.mp p)
  simp only [f,b,Complex.one_re,sub_self,mul_zero,sub_zero] at o
  have z : observe i v = observe j v := sub_eq_zero.mp
    (norm_eq_zero.mp (by nlinarith only [o] : ‖observe i v - observe j v‖ = 0))
  rw [x,y,z]

theorem Converges.detour (t : Converges β l C φ P) (r : Refinement W β)
    {i j k L : ℕ} (bound : ∀ᶠ n in atTop, (C n k).word.length ≤ L)
    (bal : ∀ᶠ n in atTop, (C n k).balanced)
    (a : ∀ᶠ n in atTop, ∃ (p q : List Dir) (h : (C n j).word = p ++ q)
      (atD : (links (1 : Field (W n))).endAt (C n j).point p = (C n k).point),
      (C n i).toContour = (C n j).splice (C n k).toContour h atD) :
    Joint.operator P i = Joint.operator P j := by
  refine t.close (k:=k) (WilsonLoop.microscopic r l (fun n => C n k) L bound bal) ?_
  filter_upwards [a] with n p U
  obtain ⟨p,q,h,x,e⟩ := p
  rw [e]
  exact Contour.splice_bound _ _ h x U

#print axioms Converges.close
#print axioms Converges.detour

end YMCS.Torus.WilsonLoop
