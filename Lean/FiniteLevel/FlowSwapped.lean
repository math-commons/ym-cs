import FlowAverage
/-!
# The signed local insertion on a sewn pair and a spare copy
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

open FiveBox.SiteCut

def plain (N : Shape) (k : ℤ) (β : ℝ) := (Torus.Z N β k).re

def inserted (N : Shape) (k : ℤ) (β : ℝ) :=
  ∑ i : Axis, (∫ U : Torus.Field N, density β k U *
    (SiteCut.mark true (0,i) U:ℂ) ∂prior N).re

lemma plain_pos (N : Shape) (k : ℤ) (u : 0 ≤ β) : 0 < plain N k β :=
  (strict_trace _ u k).2

lemma inserted_eq (N : Shape) (k : ℤ) (u : 0 ≤ β) :
    siteMean k N β = inserted N k β / plain N k β := by
  rw [siteMean,inserted,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold mean expectation
  conv_lhs => rw [(strict_trace N u k).1,Complex.div_ofReal_re]
  rfl

def unitBox (n m j i : ℕ) := (regularGrid m).lattice (panel n i) (j+1)
def factor (n m j : ℕ) (β : ℝ) := 2 * volume (regularGrid m) n (j+1) * β

def numerator (k : ℤ) (n m j : ℕ) (β : ℝ) :=
  let X := unitBox n m j 1
  let Y := unitBox n m j 2
  plain Y k β * plain X k β +
    factor n m j β * (inserted Y k β * plain X k β - inserted X k β * plain Y k β)

def divisor (k : ℤ) (n m j : ℕ) (β : ℝ) := plain (unitBox n m j 1) k β ^ 3

theorem ratio_eq (k : ℤ) (n m j : ℕ) (p : 0 ≤ β) :
    exp (-board k n m j β) =
      plain (unitBox n m j 2) k β / plain (unitBox n m j 1) k β ^ 2 := by
  unfold board ratioLog plain unitBox
  rw [neg_sub,Real.exp_sub,two_mul,Real.exp_add,Real.exp_log (strict_trace _ p _).2,
    Real.exp_log (strict_trace _ p _).2,sq]

theorem test_eq (k : ℤ) (n m j : ℕ) (x : ℝ) : tested k n m j x =
    numerator k n m j (knob j x) / divisor k n m j (knob j x) := by
  have g := (knob_pos j x).le
  have h := plain_pos (unitBox n m j 1) k g
  have y := plain_pos (unitBox n m j 2) k g
  rw [tested,weight,ratio_eq k n m j g]
  change _ * (1 + factor n m j (knob j x) * (siteMean k (unitBox n m j 2) (knob j x) -
    siteMean k (unitBox n m j 1) (knob j x))) = _
  rw [inserted_eq _ _ g,inserted_eq _ _ g]
  unfold numerator divisor
  dsimp only
  field_simp

#print axioms plain_pos
#print axioms inserted_eq
#print axioms ratio_eq
#print axioms test_eq

end YMCS.Marked.FiniteLevel.Flow
