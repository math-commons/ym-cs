import LoopTimeContactEnergy
/-!
# Limits of the squared one-link derivative and a test for instantaneous loss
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

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

open Transfer

def slopeAt (G : Grid I) (D : RowsAt I) (a : TestWord) (r : I → ℤ) (j : I) : ℝ :=
  (gradientPair (G.unitTicks j) (D j a) (r j)).re

def lossAt (G : Grid I) (D : RowsAt I) (a : TestWord) (n : ℕ) (j : I) : ℝ :=
  G.slopeAt D a (fun _ => 0) j - G.slopeAt D a (fun j => G.ticks j (width n)) j

variable {D : RowsAt I} (h : G.RowLimit f S D) (a : TestWord)
include h

lemma RowLimit.fourth : G.Samples f
    (fun j => jump (G.unitTicks j) (jump (G.unitTicks j) (bend (G.unitTicks j) (D j a))))
      (Time.fourth S a) := Samples.jump (h.third a) h.grows

lemma RowLimit.fourth_first :
    Tendsto (fun j => gradientPair (G.unitTicks j) (D j a) 0) f (𝓝 (Time.fourth S a 0)) := by
  have u : G.At f (fun j => (G.unitTicks j:ℤ)) ((1:ℝ≥0):ℝ) := by
    rw [NNReal.coe_one]
    exact h.grows.unit_ticks
  have h₁ := (h.first a).sub (h.positive a zero_lt_one u)
  have h₂ := h₁.sub (Samples.jump (h.samples a) h.grows zero_lt_one u)
  have h₃ := h₂.sub (h.second a zero_lt_one u)
  have h₄ := h₃.sub (h.third a zero_lt_one u)
  simp only [gradient_identity,UnitTime.jump,bend,Time.fourth,lowerByOne,scanBend,zero_add] at h₄ ⊢
  exact h₄

theorem RowLimit.slope_zero :
    Tendsto (G.slopeAt D a (fun _ => 0)) f (𝓝 (Time.fourth S a 0).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp (h.fourth_first a)

theorem RowLimit.slope {s : ℝ≥0} (p : 0 < s) (b : G.At f z s) :
    Tendsto (G.slopeAt D a z) f (𝓝 (Time.fourth S a s).re) := by
  unfold slopeAt
  simp only [gradient_identity]
  exact Complex.continuous_re.continuousAt.tendsto.comp (h.fourth a p b)

theorem RowLimit.loss (n : ℕ) : Tendsto (G.lossAt D a n) f
    (𝓝 ((Time.fourth S a 0).re - (Time.fourth S a (width n)).re)) :=
  (h.slope_zero a).sub (h.slope a (width_pos n)
    (h.grows.tick (NNReal.coe_pos.mpr (width_pos n))))

theorem RowLimit.derivative_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Model S H) :
    Tendsto (G.slopeAt D a (fun _ => 0)) f
      (𝓝 (‖imageTrial A.flow (A.probe a)‖^2 + (distribution A.flow (A.probe a)).real (atom 0))) := by
  rw [← A.fourth_zero]
  exact h.slope_zero a

end Grid

#print axioms Grid.RowLimit.fourth
#print axioms Grid.RowLimit.fourth_first
#print axioms Grid.RowLimit.slope_zero
#print axioms Grid.RowLimit.slope
#print axioms Grid.RowLimit.loss
#print axioms Grid.RowLimit.derivative_norm

end YMCS.Torus.WilsonLoop.Time
