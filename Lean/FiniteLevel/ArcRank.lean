import ArcSpread
/-!
# An explicit alternative aspect for stabilization at a prescribed rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Arc
open Metric

open FiveBox FiveBox.CapSignal

def height (r : ℕ) (D : ℝ) := ⌈256*(degree r)^2+degree r*freeze r (bill r D)⌉₊+1

lemma height_pos (r : ℕ) (D : ℝ) : 0 < height r D := Nat.succ_pos _

lemma fits_height (b : 0 ≤ D) (a : height r D ≤ n) :
    aspect n/4 ≤ span (radius r)/8 ∧ degree r * freeze r (bill r D) * (aspect n/4) ≤ 1/4 := by
  have v : 256*(degree r)^2 + degree r*freeze r (bill r D) ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans a))
  have h : 0 < degree r := one_pos.trans_le (degree_one r)
  have p := mul_nonneg h.le (freeze_nn (bill_nn r b) r)
  constructor
  · unfold aspect span radius
    field_simp
    linarith
  unfold aspect
  field_simp
  linarith [sq_nonneg (degree r)]

lemma Short.score (a : Short F r (aspect n/4)) (h : height r (demand r) ≤ n)
    (i : x ∈ Set.Icc 1 (2*degree r)) (j : y ∈ Set.Icc 1 (2*degree r)) :
    OneSquare.score (fun t => F t x y) (r+1) 1 ≤ target r := by
  rw [← paid_score,score_wedge]
  obtain ⟨l,k⟩ := fits_height (demand_nn _) h
  have b := (le_abs_self _).trans (a.spread l (demand_nn _) k i j)
  have w := ((paid_trace a.trace r).lists (zero_lt_one.trans_le i.1)
    (zero_lt_one.trans_le j.1)).choose_spec
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (paid_scale a.trace i j) _) b
    (wedge_nn w one_pos _) (pow_nonneg (div_nonneg (zero_le_one.trans (degree_one _))
      (exp_pos _).le) _)).trans (demand_fits r)

theorem Short.rank (a : Short F r (aspect n/4)) (o : 0 < r) (h : height r (demand r) ≤ n) :
    Stable F r := by
  refine eventual_rank a.trace o one_pos ?_
  intro x i y j X w
  simp only [mul_one] at w
  have z := a.score h i j
  exact (restore w one_pos (Nat.succ_pos r) (z.trans_lt (target_lt r))).2.trans
    (z.trans (min_le_right _ _))

#print axioms height_pos
#print axioms fits_height
#print axioms Short.score
#print axioms Short.rank
end Arc
end YMCS.Marked.FiniteLevel.ThinDisk
