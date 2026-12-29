import LoopTimeUniformLoss
/-!
# The finite fourth difference is a reflection norm of a discrete derivative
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

variable {u : ℕ}

abbrev Slots (u : ℕ) := Fin u × Bool

def response (w : Tape ℤ) (i : Slots u × Bool) :=
  move (if i.2 then 1 else 0) (superposition w i.1)

def factor (i : Slots u × Bool) : ℂ :=
  (if i.2 then -(u:ℂ) else (u:ℂ)) * coefficient i.1

variable (β : ℝ) (l : ℕ) (C : ℕ → Spatial N) (w : Tape ℤ)

theorem reflection_gradient (u : ℕ) (d : ℤ) :
    gradientPair u (channel β l C w) d =
      ∑ i : Slots u × Bool, ∑ j : Slots u × Bool,
        factor i * conj (factor j) * pair β l C (response w j) (move d (response w i)) := by
  rw [gradientPair,reflection_gram,reflection_gram,reflection_gram,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  simp only [Fintype.sum_prod_type (α₁:=Slots u) (α₂:=Bool)]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s:=(univ : Finset Bool)),← sum_sub_distrib,← sum_sub_distrib,
    ← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool,factor,response,ite_true,Bool.false_eq_true,ite_false,
    map_mul,map_neg,Complex.conj_natCast,move_move,pair_move]
  ring_nf

theorem gradient_norm (a : EvenBox N) (b : 1 ≤ β)
    (p : ∀ i : Slots u × Bool, Front N (response w i)) :
    0 ≤ gradientPair u (channel β l C w) 0 := by
  rw [reflection_gradient]
  simp only [move_zero]
  exact site_form _ _ a b _ p factor

theorem reflection_link (a : EvenBox N) (b : 1 ≤ β)
    (p : ∀ i : Slots u, Front N (superposition w i)) :
    0 ≤ gram u (channel β l C w) 1 := by
  rw [reflection_gram]
  exact shifted_form _ _ a b _ p coefficient

end UnitTime

#print axioms UnitTime.reflection_gradient
#print axioms UnitTime.gradient_norm
#print axioms UnitTime.reflection_link

end YMCS.Torus.WilsonLoop.Time
