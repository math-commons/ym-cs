import WideRational
/-!
# Odd states and high indices are cold on the initial thermal grid
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}


theorem normalized (B : Schedule) (l j : ℕ) (p : ℝ) (x y i : ℕ) :
    B.weights l j 1 x y i = weights B l j p x y i / weights B l j p x y 0 := by
  rw [Schedule.relative,weights,weights,change,mul_div_mul_left _ _ (exp_pos _).ne']

lemma seed (h : Grid (B.logs l j) p C r) (g : Light B l j p U x y)
    (u : 0 < x) (v : 0 < y) (a : x ≤ spanAt r) (b : y ≤ spanAt r) :
    max (B.tailAt l j r 1 x y) (B.oddAt l j U 1 x y) ≤ startAt r := by
  have z := h.start u v a b
  have w := line p B l j x y
  have top := heavy_top w z h.floor
  apply max_le
  · unfold Schedule.tailAt
    simp_rw [normalized B l j p]
    rw [tsum_div_const]
    exact Schedule.in_ground top (tail_small w z h.count)
  have e (i : ℕ) : (U x y).indicator (B.weights l j 1 x y) i =
      (U x y).indicator (weights B l j p x y) i / weights B l j p x y 0 := by
    by_cases t : i ∈ U x y
    · rw [Set.indicator_of_mem t,Set.indicator_of_mem t,normalized B l j p]
    rw [Set.indicator_of_notMem t,Set.indicator_of_notMem t,zero_div]
  unfold Schedule.oddAt
  simp_rw [e]
  rw [tsum_div_const]
  exact Schedule.in_ground top (subset_small w z g)

theorem propagate (h : Grid (B.logs l j) p C r) : B.Propagates l j r := by
  obtain ⟨U,cut,recut⟩ := B.wilson_identities l j r
  have w {x y : ℕ} := all_light (x:=x) (y:=y) h cut.exchange (long recut h)
  refine ⟨U,?_,cut.extend r⟩
  intro x y i k e z n g
  exact max_le (seed h (w i k e z n) (two_pos.trans_le i) (two_pos.trans_le z) k n)
    (seed h (w z n g i k) (two_pos.trans_le z) (two_pos.trans_le i) n k)

#print axioms seed
#print axioms propagate

end YMCS.Marked.FiniteLevel.WindowTest
