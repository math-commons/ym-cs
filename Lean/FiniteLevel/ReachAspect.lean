import ReachStrip
/-!
# One explicit threshold on the inverse Euclidean time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Arc FiveBox FiveBox.CapSignal
def reach (r : ℕ) : ℝ := Corner.aspect r
def threshold (r : ℕ) :=
  ⌈256*(degree r)^2 + degree r * freeze r (total r (reach r))⌉₊ + 1

lemma reach_ge (r : ℕ) : 4*degree r ≤ reach r := by
  have v : 128*degree r ^ 2 ≤ reach r := by
    unfold degree reach
    exact_mod_cast Bridge.long r
  nlinarith only [v,degree_one r]

lemma reach_four (r : ℕ) : 4 ≤ reach r := by linarith [reach_ge r,degree_one r]

lemma positive (r : ℕ) : 0 < threshold r := Nat.succ_pos _

lemma enough (a : threshold r ≤ n) :
    aspect n / 4 ≤ span (radius r)/8 ∧
      degree r * freeze r (total r (reach r)) * (aspect n / 4) ≤ 1/4 := by
  have v : 256*(degree r)^2 + degree r * freeze r (total r (reach r)) ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans a))
  have h : 0 < degree r := one_pos.trans_le (degree_one r)
  have p := mul_nonneg h.le (freeze_nn (total_nn r (reach_four r)) r)
  constructor
  · unfold aspect Arc.span radius
    field_simp
    linarith
  unfold aspect
  field_simp
  linarith [sq_nonneg (degree r)]


theorem chain (g : threshold r ≤ n) (a : Short F r (aspect n/4)) :
    Bridge.Chain (F 1 1 1) (F 1 1 (reach r)) (F 1 (reach r) (reach r))
      (F (reach r) (reach r) (reach r)) (reach r) (Bridge.ceiling r) :=
  links a (reach_ge r) (enough g).1 (enough g).2

#print axioms reach_ge
#print axioms reach_four
#print axioms positive
#print axioms enough
#print axioms chain
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
