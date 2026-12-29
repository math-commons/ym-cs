import LoopStepSwitchCap
/-!
# Removing the identity scalar after switching the high cap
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

namespace Switch

theorem renormalize {v x y r s : ℂ} {b : ℝ} (p : b ≤ 1/2)
    (a : ‖r-1‖ ≤ b) (a' : ‖s-1‖ ≤ b) (h : y = x*r) (z : v ≠ 0) :
    ‖x/v - y/(v*s)‖ ≤ 4*b*‖x/v‖ := by
  have u := (abs_norm_sub_norm_le s (1:ℂ)).trans a'
  rw [norm_one] at u
  have q : 1/2 ≤ ‖s‖ := by linarith only [(abs_le.mp u).1,p]
  have e : 0 < ‖s‖ := by linarith only [q]
  have k : ‖s-r‖/‖s‖ ≤ 4*b := by
    rw [div_le_iff₀ e]
    have t := norm_sub_le_norm_sub_add_norm_sub s 1 r
    rw [norm_sub_rev 1 r] at t
    linarith only [t,a,a',mul_le_mul_of_nonneg_left q ((norm_nonneg _).trans a)]
  have g : x/v - y/(v*s) = ((s-r)/s)*(x/v) := by
    rw [h]
    field_simp [z,norm_pos_iff.mp e]
  rw [g,norm_mul,norm_div]
  exact mul_le_mul_of_nonneg_right k (norm_nonneg _)

variable {Ω : Type*}

def Uniform (X : ℕ → Ω → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∀ i j, d ≤ i → d ≤ j → ∀ u, ‖X i u - X j u‖ ≤ ε

theorem transfer {X : ℕ → Ω → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ → Ω → ℂ, Uniform Y ∧
      ∀ᶠ i in atTop, ∀ u, ‖X i u - Y i u‖ ≤ ε) :
    Uniform X := by
  intro ε e
  have q : 0 < ε/3 := by positivity
  obtain ⟨Y,v,b⟩ := h _ q
  obtain ⟨d,y⟩ := v _ q
  obtain ⟨j,u⟩ := eventually_atTop.1 b
  refine ⟨max d j,?_⟩
  intro i r t f s
  have w := u i (by omega) s
  have w' := u r (by omega) s
  have g := y i r (by omega) (by omega) s
  rw [norm_sub_rev] at w'
  linarith only [w,w',g,norm_sub_le_norm_sub_add_norm_sub (X i s) (Y i s) (X r s),
    norm_sub_le_norm_sub_add_norm_sub (Y i s) (Y r s) (X r s)]

end Switch

end Step

#print axioms Step.Switch.renormalize
#print axioms Step.Switch.transfer

end YMCS.Torus.WilsonLoop.Time
