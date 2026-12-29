import LoopTimeBands
/-!
# A uniform mesh-order signed increment estimate for bounded-perimeter loops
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

open Vacuum.Forest LocalDet Near Mirror
variable {L : ℕ} {D c : ℝ}

theorem signed (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D) (u : Funded N β k D c)
    (C : Spatial N) (Y : List (Layer N 2)) (a : 0 < L) (w : C.word.length ≤ L) :
    ‖mean β k (square C Y)‖ ≤ (6*base c L+8) * prefactor β L := by
  let S := flags C.point C.word
  let q := fun n => mask (radius β c L n) S
  let g := fun n => mean β k (square C Y * q n)
  have h : 0 < β := by linarith
  have e : 0 ≤ prefactor β L := by unfold prefactor; positivity
  have v : 1 ≤ base c L := base_one u.1 L
  have t (n : ℕ) : Controlled β k (rate n) (q n - 1) :=
    charged d b p u ((flags_card _ _).trans w) n
  refine geometric_bound g _ e v ?_ ?_ ?_
  · refine (band_bound C Y h u.1 a w (inside_mask (radius_pos h u.1 L 0) S)
      (first_control d (t 0))).trans_eq ?_
    ring
  · intro n
    rw [show g (n+1)-g n = mean β k (square C Y * (q (n+1)-q n)) by
      rw [mul_sub,map_sub]]
    refine le_trans (band_bound C Y h u.1 a w
      (inside_band (radius_pos h u.1 L n) (radius_mono h c L n) S)
      (band_control (t (n+1)) (t n))) (combine v e)
  intro n
  rw [show g n - mean β k (square C Y) = mean β k (square C Y * (q n-1)) by
    rw [mul_sub,mul_one,map_sub]]
  exact (t n).square _ _ _

def constant (k : ℤ) (D : ℝ) (L : ℕ) :=
  (6 * base (fee k D) L + 8) * (2304 * (L:ℝ)^2)

theorem uniform (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (v : Real.log β ≤ BulkFree.volume N)
    (C : Spatial N) (Y : List (Layer N 2)) (a : 0 < L) (w : C.word.length ≤ L) :
    ‖expectation β k (fun U =>
      ((insertion C 0).fn U - (insertion C 1).fn U)^2 * Layer.eval Y U)‖ ≤
      constant k D L / β := by
  rw [constant,mul_div_assoc]
  exact signed d b p (fund p k v) C Y a w

theorem step (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (v : Real.log β ≤ BulkFree.volume N) (l : ℕ)
    (C : ℕ → Spatial N) (i : ℕ) (x : Tape ℤ) (a : 0 < L)
    (w : (C i).word.length ≤ L) :
    ‖stepIncrement β l C i x‖ ≤ constant l D L / β := by
  have e : (fun U => read C (reverse x) U * read C (move 1 x) U) =
      Layer.eval (films C (reverse x ++ move 1 x)) := (funext (read_append C _ _)).symm
  have h := uniform (k:=(l:ℤ)) d b p v (C i) (films C (reverse x ++ move 1 x)) a w
  rw [← e] at h
  exact h

end Ribbon

#print axioms Ribbon.signed
#print axioms Ribbon.uniform
#print axioms Ribbon.step

end YMCS.Torus.WilsonLoop.Time
