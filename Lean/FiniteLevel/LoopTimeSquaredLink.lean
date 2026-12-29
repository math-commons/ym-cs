import LoopTimeUnitEvery
/-!
# The squared discrete derivative cancels both averaging denominators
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace UnitTime

variable (g : ℤ → ℂ) (u : ℕ)

def translate (d : ℤ) (g : ℤ → ℂ) (s : ℤ) := g (s+d)

lemma translated_jump (d r : ℤ) : jump u (translate d g) r = jump u g (r+d) := by
  simp only [translate,jump]
  rw [add_right_comm r]

lemma translated_bend (d r : ℤ) : bend u (translate d g) r = bend u g (r+d) := by
  simp only [bend,jump,translate]
  ring_nf

lemma translated_gram (d r : ℤ) : gram u (translate d g) r = gram u g (d+r) := by
  simp only [gram,translated_bend,add_assoc,add_comm r d]

lemma first_change (d : ℤ) :
    (u:ℂ) * (gram u g d - gram u g (d+1)) =
      mean u (fun r => jump u (bend u g) (d+r)) := by
  have h := energy_average (translate d g) u
  rw [energy,translated_gram,translated_gram,add_zero] at h
  refine h.trans (congrArg (mean u) ?_)
  funext r
  rw [jump,translated_bend,translated_bend,jump]
  ring_nf

def gradientPair (u : ℕ) (g : ℤ → ℂ) (d : ℤ) :=
  (u:ℂ)^2 * ((gram u g d - gram u g (d+1)) - (gram u g (d+1) - gram u g (d+1+1)))

theorem gradient_identity (d : ℤ) :
    gradientPair u g d = jump u (jump u (bend u g)) d := by
  rw [gradientPair,pow_two,mul_assoc,mul_sub (u:ℂ),first_change,first_change,mean_sub]
  have h (s : ℤ) : d + 1 + s = d + s + 1 := by omega
  simp_rw [h]
  exact telescope (jump u (bend u g)) u d

lemma gradient_bound {C : ℝ} (p : ∀ r, ‖g r‖ ≤ C) (d : ℤ) :
    ‖gradientPair u g d‖ ≤ 16*C := by
  rw [gradient_identity]
  exact (jump_bound _ u (jump_bound _ u (bend_bound g u p)) d).trans_eq (by ring)

end UnitTime

#print axioms UnitTime.translated_jump
#print axioms UnitTime.translated_bend
#print axioms UnitTime.translated_gram
#print axioms UnitTime.first_change
#print axioms UnitTime.gradient_identity
#print axioms UnitTime.gradient_bound

end YMCS.Torus.WilsonLoop.Time
