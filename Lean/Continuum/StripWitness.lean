import StripMoment
/-! Conditional nontriviality for the same limiting strip correlations. The moment bounds need only hold eventually, with a common positive lower bound. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {A : ℕ → ℕ × ℕ → ℝ} {E : ℕ → ℕ → ℝ} {d : ℕ} {D : ℕ → ℝ}
  {G V : ℕ → ℝ → ℝ} {B α m : ℝ} {g : ℝ → ℝ}

theorem Transfer.moments (t : Transfer A E d D m G V g)
    (e : ∀ᶠ n in atTop, ∀ i, 0 ≤ E n i)
    (w : ∀ᶠ n in atTop, Moment (A n) (E n) α B) (p : 0 ≤ s) :
    s*α - s^2/2*B ≤ g 0 - g s := by
  have a := (t.shrink.const_mul s).rexp
  have b := (t.discard s p).add (a.mul
    (((t.limit 0 le_rfl).sub_const (s*α)).add_const (s^2/2*B)))
  simp only [mul_zero,exp_zero,one_mul,zero_add] at b
  suffices h : g s ≤ g 0 - s*α + s^2/2*B by linarith
  refine le_of_tendsto_of_tendsto (t.limit s p) b ?_
  filter_upwards [t.split,e,w,t.series 0 le_rfl,t.series s p,t.initial s p]
    with n v f k i j l
  rw [show term (A n) (E n) 0 = A n by funext i; simp [term]] at i
  exact k.estimate p f v.2 i j l

def Signal (g : ℝ → ℝ) (α B : ℝ) :=
  ∀ s : ℝ, 0 ≤ s → s*α - s^2/2*B ≤ g 0 - g s

lemma Signal.test (h : Signal g α B) (a : 0 < α) (b : 0 < B) :
    α^2/(2*B) ≤ g 0 - g (α/B) := by
  refine le_trans ?_ (h _ (div_pos a b).le)
  exact le_of_eq (by field_simp; ring)

variable {μ h : ℝ} {S : Spectrum F}
  {L : ℕ → ℝ} {P : ℕ → MatrixEntries}

def Excites (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries)
    (μ h α B : ℝ) :=
  ∀ᶠ n in atTop, Moment (entry (P n) (states S L n) μ h (L n))
    (shifted (states S L n) μ) α B

theorem Control.signal (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) (w : Plane S L P μ h g) (u : Excites S L P μ h α B) :
    Signal g α B := by
  have m := (c.transfer l r w)
  intro s p
  apply m.moments _ u p
  filter_upwards [l.eventually (eventually_gt_atTop 0)] with n a
  exact energy_nn (S.heat _ _ a a) r.speed

end Strip

end Exterior
end YMCS.Five
end
