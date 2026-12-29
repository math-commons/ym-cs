import ReachRectangle
/-!
# Restoring the first spatial score on a bounded-width strip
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
open Arc

lemma lower (a : Trace F) (r : ℕ) (i : 1 ≤ x) (j : x ≤ R) (u : 1 ≤ y) (v : y ≤ 4) :
    -heightLoss r R ≤ paid F r 1 x y := by
  have p := one_pos.trans_le i
  have q := one_pos.trans_le u
  have z : 0 ≤ rate r := mul_nonneg (by norm_num) (log_nonneg (degree_one _))
  have w := mul_le_mul_of_nonneg_left (mul_le_mul j v q.le (p.le.trans j)) z
  rw [paid,one_mul,heightLoss,mul_comm 4 R]
  linarith only [w,adjusted_nn a one_pos p q]

lemma strip (a : Short F r t) (p : 4*degree r ≤ R) (l : t ≤ span (radius r)/8)
    (k : degree r * freeze r (total r R)*t ≤ 1/4) (i : 1 ≤ x) (j : x ≤ R) :
    Strip F r x (precision r R) := by
  intro y u v
  rw [← paid_score]
  exact recover_score ((paid_trace a.trace r).lists (one_pos.trans_le i)
    (one_pos.trans_le u)).choose_spec (lower a.trace r i j u v)
      (rectangle a p l k i j u v)

theorem links (a : Short F r t) (p : 4*degree r ≤ R) (l : t ≤ span (radius r)/8)
    (k : degree r * freeze r (total r R)*t ≤ 1/4) :
    Bridge.Chain (F 1 1 1) (F 1 1 R) (F 1 R R) (F R R R) R (Bridge.ceiling r) := by
  have g : 4 ≤ R := by linarith [degree_one r]
  have i : 1 ≤ R := by linarith
  exact telescope a.trace g (strip a p l k le_rfl i) (strip a p l k i le_rfl)

#print axioms lower
#print axioms strip
#print axioms links
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
