import DiskBoth
/-!
# Quantitative propagation from a square to the exterior starting window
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

def atSquare (F : Box) (r : ℕ) (s x y : ℝ) :=
  wedge (fun t => paid F r t x y) (r+1) s

def required (r : ℕ) (D : ℝ) := fee (radius r) (fee (radius r) D)

lemma required_pos (r : ℕ) (a : 0 ≤ D) : 0 < required r D :=
  fee_pos _ (fee_pos _ a).le

lemma enter (a : Trace F) (e : OneSquare.seed F (r+1) < 1) :
    atSquare F r (1/2) (1/2) (1/2) ≤ OneSquare.seed F (r+1) := by
  let f := fun t => paid F r t (1/2) (1/2)
  have h : (0:ℝ) < 1/2 := by norm_num
  have j : (0:ℝ) < 1/4 := by norm_num
  have w := ((paid_trace a r).lists h h).choose_spec
  have z : wedge f (r+1) (1/4) ≤ OneSquare.seed F (r+1) := by
    have k : f (1/4) ≤ 0 := paid_cap a e le_rfl le_rfl le_rfl
    have b : exp (f (1/4)) / ((r+1:ℕ):ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (exp_le_one_iff.mpr k).trans (by push_cast; linarith)

    rw [score_recover (Nat.succ_pos r)]
    have y : score f (r+1) (1/4) = OneSquare.seed F (r+1) := paid_score _ _ _ _ _
    exact (mul_le_of_le_one_right (score_nn w j _) (pow_le_one₀ (by positivity) b)).trans_eq y
  have q := wedge_cool w j (by norm_num : (1:ℝ)/4 ≤ 1/2) (r+1)
  rw [show (1:ℝ)/2/(1/4) = 2 by norm_num,show (2:ℝ) = ↑(2:ℕ) by norm_num,
    rpow_natCast,pow_two] at q
  exact q.trans ((mul_le_of_le_one_right (wedge_nn w j _) (z.trans e.le)).trans z)

theorem spread (a : Trace F) (d : 0 ≤ D)
    (q : OneSquare.seed F (r+1) ≤ exp (-required r D))
    (i : x ∈ Set.Icc 1 (2*degree r)) (j : y ∈ Set.Icc 1 (2*degree r)) :
    atSquare F r 1 x y ≤ exp (-D) := by
  have b := q.trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos (required_pos _ d)))
  have t : atSquare F r (3/4) x (1/2) ≤ exp (-fee (radius r) D) := by
    rw [show (3:ℝ)/4 = 1/2+1/4 by norm_num]
    exact (first_cross a b).extend (radius_big r) le_rfl (by norm_num) (fee_pos _ d).le
      ((enter a b).trans q) i.1 (fits i)
  rw [show atSquare F r 1 x y = atSquare F r (3/4+1/4) x y by norm_num]
  exact (second_cross a b i.1).extend (radius_big r) (by norm_num) le_rfl d t j.1 (fits j)

#print axioms required_pos
#print axioms enter
#print axioms spread

end YMCS.Marked.FiniteLevel.ThinDisk
