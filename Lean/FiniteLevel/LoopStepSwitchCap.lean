import LoopStepThermalCompatibility
/-!
# A cap switch on a fine prefix without a variation charge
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

variable {b r w : ℕ → ℝ} {h d j : ℕ}

/-- A change of cap paid in the analytic norm on a whole fine prefix.
The argument does not use the variation of the signed integral. -/
theorem upper (endpt : r d = 0) (p : ∀ s, h ≤ s → s ≤ d → 0 ≤ b s)
    (q : ∀ s, h ≤ s → s < d → 4*b (s+1) ≤ b s)
    (step : ∀ s, h ≤ s → s < d → r s ≤ b s + 2*r (s+1))
    (x : h ≤ j) (y : j ≤ d) : r j ≤ 2*b j := by
  induction y using Nat.decreasingInduction with
  | self => linarith only [endpt,p d x le_rfl]
  | of_succ i u ih =>
    linarith only [step i x u,q i x u,ih (by omega)]

theorem decay (endpt : w j ≤ 2*b j)
    (q : ∀ s, h ≤ s → s < j → 4*b (s+1) ≤ b s)
    (step : ∀ s, h ≤ s → s < j → w s ≤ 2*w (s+1))
    (x : h ≤ j) :
    w h ≤ 2*b h*(1/2:ℝ)^(j-h) := by
  suffices t : ∀ i, h ≤ i → i ≤ j → w i ≤ 2*b i*(1/2:ℝ)^(j-i) from t h le_rfl x
  intro i a y
  induction y using Nat.decreasingInduction with
  | self => simpa using endpt
  | of_succ i u ih =>
    rw [show j-i = j-(i+1)+1 by omega,pow_succ]
    have k : 0 ≤ (1/2:ℝ)^(j-(i+1)) := by positivity
    linarith only [step i a u,ih (by omega),mul_le_mul_of_nonneg_right (q i a u) k]

theorem hybrid (endpt : r d = 0) (p : ∀ s, h ≤ s → s ≤ d → 0 ≤ b s)
    (q : ∀ s, h ≤ s → s < d → 4*b (s+1) ≤ b s)
    (step : ∀ s, h ≤ s → s < d → r s ≤ b s + 2*r (s+1))
    (match_at : w j = r j)
    (after : ∀ s, h ≤ s → s < j → w s ≤ 2*w (s+1))
    (x : h ≤ j) (y : j ≤ d) :
    w h ≤ 2*b h*(1/2:ℝ)^(j-h) :=
  decay (match_at.trans_le (upper endpt p q step x y))
    (fun s a v => q s a (v.trans_le y)) after x

end Switch

end Step

#print axioms Step.Switch.upper
#print axioms Step.Switch.decay
#print axioms Step.Switch.hybrid

end YMCS.Torus.WilsonLoop.Time
