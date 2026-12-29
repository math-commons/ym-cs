import ArcMass
/-!
# Cooling the thermal mass to an exterior coefficient on the small square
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

def freeze (r : ℕ) (D : ℝ) := 2*(D+((r:ℝ)+2)*log (degree r))

lemma freeze_nn (b : 0 ≤ D) (r : ℕ) : 0 ≤ freeze r D := by
  have p := log_nonneg (degree_one r)
  unfold freeze
  positivity

lemma frozen (r : ℕ) (D : ℝ) :
    degree r ^ (r+1) * (degree r * exp (-freeze r D/2)) = exp (-D) := by
  have p : 0 < degree r := one_pos.trans_le (degree_one r)
  rw [← mul_assoc,← pow_succ]
  conv_lhs =>
    lhs
    arg 1
    rw [← exp_log p]
  rw [← exp_nat_mul,← exp_add]
  congr 1
  push_cast
  unfold freeze
  ring

theorem Short.cool (a : Short F r t) (l : t ≤ span (radius r)/8)
    (b : 0 ≤ D) (k : degree r*freeze r D*t ≤ 1/4)
    (i : near r x) (j : near r y) : |atSquare F r 1 x y| ≤ exp (-D) := by
  have g : (0:ℝ) < 1/2 := by norm_num
  have v : t ≤ 1/2 := by linarith [span_small (four r)]
  obtain ⟨X,w⟩ := (adjusted_trace a.trace).lists (g.trans_le i.1) (g.trans_le j.1)
  have m := a.mass_bound l i j w
  have q : mass (Exterior.thermal X t) ≤ ((r:ℝ)+1)*(1-freeze r D*t) := by
    change _ ≤ degree r*(1-freeze r D*t)
    linarith
  have u := (pop_upper (v:=(x,y)) (F:=OneSquare.adjusted F) w r).trans
    (Thin.top_cover w a.pos v (freeze_nn b _) q)
  have p : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have z : probExterior (OneSquare.adjusted F) r (x,y) ≤ degree r*exp (-freeze r D/2) := by
    by_cases h : 0 ≤ probExterior (OneSquare.adjusted F) r (x,y)
    · exact (le_mul_of_one_le_left h p).trans u
    exact (le_of_not_ge h).trans (mul_nonneg (zero_le_one.trans (degree_one _)) (exp_pos _).le)
  exact (a.wedge_bound i.1 j.1).trans ((mul_le_mul_of_nonneg_left z
    (pow_nonneg (zero_le_one.trans (degree_one _)) _)).trans_eq (frozen r D))

#print axioms freeze_nn
#print axioms frozen
#print axioms Short.cool
end Arc
end YMCS.Marked.FiniteLevel.ThinDisk
