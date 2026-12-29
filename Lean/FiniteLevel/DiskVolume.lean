import DiskCost
/-!
# Common volume subtraction for every real heat direction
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

def rate (r : ℕ) := 128*log (degree r)

def paid (F : Box) (r : ℕ) : Box :=
  fun t x y => OneSquare.adjusted F t x y - rate r*(t*x*y)

lemma paid_trace (a : Trace F) (r : ℕ) : Trace (paid F r) := by
  have b := adjusted_trace a
  constructor
  · intro t x y i j k
    simp only [paid,b.turn i j k]
    ring
  intro x y i j
  obtain ⟨X,w⟩ := b.lists i j
  have g : (fun t => paid F r t x y) =
      (fun t => OneSquare.adjusted F t x y - t*(rate r*x*y)) := by
    funext t
    unfold paid
    ring
  rw [g]
  exact ⟨_,OneSquare.shifted w (rate r*x*y)⟩

lemma paid_score (F : Box) (r : ℕ) (t x y : ℝ) :
    score (fun s => paid F r s x y) (r+1) t =
    score (fun s => F s x y) (r+1) t := by
  have g : (fun s => paid F r s x y) =
      (fun s => OneSquare.adjusted F s x y - s*(rate r*x*y)) := by
    funext u
    unfold paid
    ring
  rw [g,score_shift,score_adjusted]

lemma paid_cap (a : Trace F) (e : OneSquare.seed F (r+1) < 1)
    (i : 1/4 ≤ t) (j : 1/2 ≤ x) (k : 1/2 ≤ y) : paid F r t x y ≤ 0 := by
  have h := price_bound a (Nat.succ_pos r) e
  apply sub_nonpos.mpr
  refine (adjusted_upper a i j k).trans ?_
  have p : 0 < t := by linarith
  have q : 0 < x := by linarith
  have g : 0 < y := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [rate,degree_cast]
  linarith

lemma paid_floor (a : Trace F) (r : ℕ) (j : x ∈ Set.Icc 1 (2*degree r))
    (k : y ∈ Set.Icc 1 (2*degree r)) :
    -(rate r * (2*degree r)^2) ≤ paid F r 1 x y := by
  have p := zero_lt_one.trans_le j.1
  have q := zero_lt_one.trans_le k.1
  have z : 0 ≤ rate r := mul_nonneg (by norm_num) (log_nonneg (degree_one _))
  have u := mul_le_mul_of_nonneg_left (mul_le_mul j.2 k.2 q.le (p.le.trans j.2)) z
  rw [paid,one_mul,pow_two]
  linarith only [u,adjusted_nn a one_pos p q]

#print axioms paid_trace
#print axioms paid_score
#print axioms paid_cap
#print axioms paid_floor

end YMCS.Marked.FiniteLevel.ThinDisk
