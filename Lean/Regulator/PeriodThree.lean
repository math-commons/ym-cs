import PeriodSlope
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section
variable {n x y z a b s t δ : ℝ}
variable (T : ThermalGrid n)

theorem ThermalGrid.three_close (w : 0 ≤ δ)
    (s₀ : Interval x a δ) (s₁ : Interval y b δ) (s₂ : Interval z s δ)
    (i : T.allowed x) (j : T.allowed y) (k : T.allowed z)
    (l : T.allowed a) (m : T.allowed b) (r : T.allowed s) :
    |T.pressure x y z - T.pressure a b s| ≤ 3*δ*n := by
  have f := T.close w s₀ s₁.1 s₂.1 i l j k
  have t := s₀.1.trans s₀.2.1
  have u := s₁.1.trans s₁.2.1
  have g := T.close w s₁ t s₂.1 j m l k
  have h := T.close w s₂ t u k r l m
  rw [← T.swap _ _ _ l j k,← T.swap _ _ _ l m k] at g
  rw [← T.cycle _ _ _ l m k,← T.cycle _ _ _ l m r] at h
  rw [abs_le] at f g h ⊢
  constructor <;> linarith only [f,g,h]

end
end YMCS.StripPrice
