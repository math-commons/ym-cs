import PeakShiftLength
/-!
# All smoothing errors cost at most a constant times the physical width
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
variable {J K : E →ₗ[ℝ] E} {n k : ℕ} {a d q : ℝ}
variable {w : I → E} {l : ℝ}
def budget (u q r l : ℝ) := 2*u^2*q*r + 2*u*l

theorem error_price (ht : 0 < t) (hh : h ≤ t^3) (hr : 0 ≤ r) (hl : 0 ≤ l)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (e₀ : b ≤ u*t) (e₁ : m*t ≤ u) (e₂ : (b+m)*t ≤ 2*u) :
    error h q b m r l ≤ budget u q r l * t := by
  have z₀ : m*(h*(b+m)) ≤ 2*u^2*t := by
    calc
      _ ≤ m*(t^3*(b+m)) := by gcongr
      _ = m*t*((b+m)*t)*t := by ring
      _ ≤ u*(2*u)*t := by gcongr
      _ = _ := by ring
  have z₁ := mul_le_mul_of_nonneg_right z₀ (mul_nonneg hq hr)
  have z₂ := mul_le_mul_of_nonneg_right e₀ hl
  unfold error budget
  linarith only [z₁,z₂]

theorem physical (hh : 0 < h) (ht : 0 < t) (small : t ≤ 1) (low : h ≤ t^3)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hl : 0 ≤ l) (hq : 0 ≤ q)
    (curve : ∀ i j, Curved h (A i) (A j) c) :
    ∃ (n : ℕ) (b m : ℝ), 0 < n ∧ t ≤ n*h ∧ n*h ≤ 2*t ∧
      Averager h A (box A n) b m ∧ b ≤ rate I c*t ∧ m*t ≤ rate I c ∧
      error h q b m r l ≤ budget (rate I c) q r l * t := by
  obtain ⟨n,p,lo,hi⟩ := choose_length hh ht small low
  have f := box_bounds p hh hc curve
  obtain ⟨z₀,z₁,z₂⟩ := average_prices I ht small hc lo hi
  exact ⟨n,_,_,p,lo,hi,f,z₀,z₁,error_price ht low hr hl hq (by unfold rate; positivity)
    f.high f.cost z₀ z₁ z₂⟩

#print axioms error_price
#print axioms physical

end YMCS.Peak.Shift
