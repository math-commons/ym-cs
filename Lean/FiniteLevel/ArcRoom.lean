import ArcSquare
/-!
# Maintaining a quarter unit of thermal slack under small changes of width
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

def near (r : ℕ) (x : ℝ) := 1/2 ≤ x ∧ x ≤ 1/2 + span (radius r)

lemma four (r : ℕ) : 4 ≤ radius r := by unfold radius; linarith [degree_one r]

lemma near_area (i : near r x) (j : near r y) :
    1 ≤ 4*x*y ∧ 4*x*y ≤ 1+6*span (radius r) ∧ 4*x*y ≤ 4 := by
  have s := span_small (four r)
  have g := span_pos (four r)
  have l := mul_le_mul i.1 j.1 (by norm_num) (by linarith [i.1])
  have u := mul_le_mul i.2 j.2 (by linarith [j.1]) (by positivity)
  constructor
  · linarith
  constructor <;> nlinarith

lemma margin (r : ℕ) : log (testPrice r) + 1/(4*degree r) ≤ log (degree r-1/4) := by
  have p : 0 < degree r := one_pos.trans_le (degree_one r)
  have h : 0 < degree r-1/4 := by linarith [degree_one r]
  have i := testPrice_pos r
  have z := log_le_sub_one_of_pos (div_pos i h)
  rw [log_div i.ne' h.ne'] at z
  have q : testPrice r / (degree r-1/4) - 1 ≤ -(1/(4*degree r)) := by
    rw [sub_le_iff_le_add,div_le_iff₀ h]
    have a : testPrice r = degree r-1/2 := by unfold testPrice degree;ring
    rw [a]
    field_simp
    linarith
  linarith

lemma room (h : 0 < t) (l : t ≤ span (radius r)/8)
    (i : near r x) (j : near r y) :
    4*x*y*(log (testPrice r)+rate r*(t*(1/2)*(1/2))) ≤ log (degree r-1/4) := by
  have p : 0 < degree r := one_pos.trans_le (degree_one r)
  have s := span_pos (four r)
  obtain ⟨a,b,c⟩ := near_area i j
  have w : log (testPrice r) ≤ degree r := by
    have e : testPrice r ≤ degree r := by unfold testPrice degree; linarith
    linarith [log_le_sub_one_of_pos (testPrice_pos r)]
  have q : rate r ≤ 128*degree r := by unfold rate; linarith [log_le_sub_one_of_pos p]
  have v := mul_le_mul w (show 4*x*y-1 ≤ 6*span (radius r) by linarith)
    (by linarith : 0 ≤ 4*x*y-1) p.le
  have z : rate r*(t*(1/2)*(1/2)) ≤ 4*degree r*span (radius r) := by
    linarith [mul_le_mul_of_nonneg_right q h.le,mul_le_mul_of_nonneg_left l p.le]
  have m := mul_le_mul z c (by linarith : 0 ≤ 4*x*y) (by positivity)
  have fit : 22*degree r*span (radius r) ≤ 1/(4*degree r) := by
    unfold span radius
    field_simp
    norm_num
  linarith only [margin r,v,m,fit]

#print axioms four
#print axioms near_area
#print axioms margin
#print axioms room
end Arc
end YMCS.Marked.FiniteLevel.ThinDisk
