import BulkTail
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section
variable {n x y z a b s t δ : ℝ}
variable (T : ThermalGrid n)

theorem ThermalGrid.three_gap
    (s₀ : 2 ≤ x) (s₁ : 2 ≤ y) (s₂ : 2 ≤ z)
    (e₀ : x ≤ a) (e₁ : y ≤ b) (e₂ : z ≤ s)
    (i : T.allowed x) (j : T.allowed y) (k : T.allowed z)
    (l : T.allowed a) (m : T.allowed b) (r : T.allowed s) :
    0 ≤ T.pressure x y z - T.pressure a b s ∧
      T.pressure x y z - T.pressure a b s ≤ (2/x+2/y+2/z)*n := by
  have f := T.gap s₀ e₀ s₁ s₂ i l j k
  have t := s₀.trans e₀
  have u := s₁.trans e₁
  have g := T.gap s₁ e₁ t s₂ j m l k
  have h := T.gap s₂ e₂ t u k r l m
  rw [← T.swap _ _ _ l j k,← T.swap _ _ _ l m k] at g
  rw [← T.cycle _ _ _ l m k,← T.cycle _ _ _ l m r] at h
  constructor <;> linarith only [f.1,g.1,h.1,f.2,g.2,h.2]

end
end YMCS.StripPrice
