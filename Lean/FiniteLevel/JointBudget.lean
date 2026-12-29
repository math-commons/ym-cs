import JointWedge
/-!
# The cooling allowance can include spare places in the rank ceiling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Collective
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Recenter Arc
open FiveBox FiveBox.CapSignal
def spare (j r : ℕ) := 4*(degree r - (degree j-1/4))
def request (r : ℕ) (D : ℝ) := D + degree r * log (degree r)
def depth (j r : ℕ) := ⌈256*(degree r)^2+request r (total r (reach r))/spare j r⌉₊ + 1

lemma spare_ge (a : j ≤ r) : 1 ≤ spare j r := by
  have g : (j:ℝ) ≤ r := by exact_mod_cast a
  unfold spare degree
  linarith

lemma request_nn (r : ℕ) (e : 0 ≤ D) : 0 ≤ request r D :=
  add_nonneg e (mul_nonneg (zero_le_one.trans (degree_one _)) (log_nonneg (degree_one _)))

lemma positive (j r : ℕ) : 0 < depth j r := Nat.succ_pos _

lemma room (a : j ≤ r) (v : depth j r ≤ n) :
    aspect n/4 ≤ span (radius r)/8 ∧ request r (total r (reach r)) ≤ spare j r * n := by
  have u := (Nat.le_ceil (256*(degree r)^2+request r (total r (reach r))/spare j r)).trans
    (Nat.cast_le.mpr ((Nat.le_succ _).trans v))
  have h := one_pos.trans_le (degree_one r)
  have p := one_pos.trans_le (spare_ge a)
  have z := div_nonneg (request_nn r (total_nn r (reach_four r))) p.le
  constructor
  · unfold aspect Arc.span radius
    field_simp
    linarith
  exact (div_le_iff₀' p).mp (by linarith [sq_nonneg (degree r)])

lemma payment (a : j ≤ r) (v : request r D ≤ spare j r * n) :
    factor (1/(aspect n/4)) (degree r) (degree j-1/4) * degree r^(r+1) ≤ exp (-D) := by
  have p := one_pos.trans_le (degree_one r)
  have e : 1/(aspect n/4) = 4*((n:ℝ)+1) := by unfold aspect; field_simp
  have q : degree j ≤ degree r := by unfold degree; gcongr
  rw [e,factor]
  conv_lhs =>
    rhs
    arg 1
    rw [← exp_log p]
  rw [← exp_nat_mul,← exp_add,← degree_cast,exp_le_exp]
  unfold request spare at v
  linarith only [v,q]

#print axioms spare_ge
#print axioms request_nn
#print axioms positive
#print axioms room
#print axioms payment
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
