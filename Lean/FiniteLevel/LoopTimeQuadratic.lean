import LoopTimeExactCost
/-!
# A purely quadratic perimeter bound for every simple contour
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

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

open Vacuum.Forest LocalDet Near Layer Mirror
variable {c D : ℝ} {L m : ℕ}

def priceFactor (c : ℝ) := 1152 * (6*(c+Real.log 4)+14)

lemma priceFactor_pos (h : 0 ≤ c) : 0 < priceFactor c := by
  have v := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  unfold priceFactor
  positivity

theorem bounded_multiplicity (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (u : Funded N β k D c) (C : Spatial N) (Y : List (Layer N 2))
    (v : 0 < L) (j : C.word.length ≤ L) (w : 0 < m) (a : Multiplicity C m) :
    ‖mean β k (square C Y)‖ ≤ priceFactor c * m * (L:ℝ)^2 / β := by
  have h : 0 < β := by linarith
  have e := (mass_repeated C a).trans (mul_le_mul_of_nonneg_left
    (show (C.word.length:ℝ) ≤ L by exact_mod_cast j) (Nat.cast_nonneg _))
  refine (exact_cost d b p u C Y (by positivity) e).trans ?_
  have r : ((visits C).toFinset.card:ℝ) ≤ L := by
    rw [visits,distinct_faces]
    exact_mod_cast (flags_card C.point C.word).trans j
  have g : 0 ≤ c + Real.log 4 := add_nonneg u.1 (Real.log_nonneg (by norm_num))
  have y : 6*priceAt c (visits C).toFinset+8 ≤ (6*(c+Real.log 4)+14)*(L:ℝ) := by
    unfold priceAt
    have z : 1 ≤ (L:ℝ) := by exact_mod_cast v
    linarith only [mul_le_mul_of_nonneg_left r g,z]
  refine (mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ 1152*((m:ℝ)*L)/β)).trans_eq ?_
  unfold priceFactor
  ring

theorem simple (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (y : Real.log β ≤ BulkFree.volume N)
    (C : Spatial N) (Y : List (Layer N 2)) (v : 0 < L) (j : C.word.length ≤ L) (a : Simple C) :
    ‖expectation β k (fun U =>
      ((insertion C 0).fn U - (insertion C 1).fn U)^2 * Layer.eval Y U)‖ ≤
      priceFactor (fee k D) * (L:ℝ)^2 / β := by
  have e := bounded_multiplicity d b p (fund p k y) C Y v j zero_lt_one a
  rw [Nat.cast_one,mul_one] at e
  exact e

theorem step_simple (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (y : Real.log β ≤ BulkFree.volume N) (l : ℕ) (C : ℕ → Spatial N) (i : ℕ) (x : Tape ℤ)
    (v : 0 < L) (j : (C i).word.length ≤ L) (a : Simple (C i)) :
    ‖stepIncrement β l C i x‖ ≤ priceFactor (fee l D) * (L:ℝ)^2 / β := by
  have e : (fun U => read C (reverse x) U * read C (move 1 x) U) =
      Layer.eval (films C (reverse x ++ move 1 x)) := (funext (read_append C _ _)).symm
  have h := simple (k:=(l:ℤ)) d b p y (C i) (films C (reverse x ++ move 1 x)) v j a
  rw [← e] at h
  exact h

end Ribbon

#print axioms Ribbon.priceFactor_pos
#print axioms Ribbon.bounded_multiplicity
#print axioms Ribbon.simple
#print axioms Ribbon.step_simple

end YMCS.Torus.WilsonLoop.Time
