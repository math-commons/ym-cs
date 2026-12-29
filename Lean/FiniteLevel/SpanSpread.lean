import SpanElementary
/-!
# Independent spatial reach and exterior degree for the two analytic continuations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Bridge
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}
open Arc

lemma span_anti (p : r ≤ L) : span (radius L) ≤ span (radius r) := by
  have u : 0 < radius r := one_pos.trans (radius_big r)
  have v : radius r ≤ radius L := by unfold radius degree; gcongr
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem spread_far (a : Short F r t) (p : r ≤ L) (l : t ≤ span (radius r)/8)
    (b : 0 ≤ D) (k : degree r * freeze r (bill L D)*t ≤ 1/4)
    (i : x ∈ Set.Icc 1 (2*degree L)) (j : y ∈ Set.Icc 1 (2*degree L)) :
    |atSquare F r 1 x y| ≤ exp (-D) := by
  have g : (1:ℝ)/2 ≤ 1 := by norm_num
  have w := span_anti p
  refine Arc.read (four L) b ((a.second i.1).lift (radius_big L) g r) ?_ j.1 (fits j)
  intro y u v
  refine Arc.read (x:=x) (f:=fun z => atSquare F r 1 z y) (four L) (expense_nn (four _) b)
    ((a.first u).lift (radius_big L) g r) ?_ i.1 (fits i)
  intro x q z
  exact a.cool l (bill_nn _ b) k ⟨q,by linarith only [z,w]⟩ ⟨u,by linarith only [v,w]⟩

def fee (r L : ℕ) := rate r*(2*degree L)^2
def budget (r L : ℕ) := degree r * (log (degree r) + fee r L + log 128)

lemma fee_nn (r L : ℕ) : 0 ≤ fee r L :=
  mul_nonneg (mul_nonneg (by norm_num) (log_nonneg (degree_one _))) (sq_nonneg _)

lemma budget_nn (r L : ℕ) : 0 ≤ budget r L :=
  mul_nonneg (zero_le_one.trans (degree_one _)) (add_nonneg
    (add_nonneg (log_nonneg (degree_one _)) (fee_nn _ _)) (log_nonneg (by norm_num)))

lemma floor (a : Trace F) (r : ℕ) (j : x ∈ Set.Icc 1 (2*degree L))
    (k : y ∈ Set.Icc 1 (2*degree L)) : -fee r L ≤ paid F r 1 x y := by
  have p := zero_lt_one.trans_le j.1
  have q := zero_lt_one.trans_le k.1
  have z : 0 ≤ rate r := mul_nonneg (by norm_num) (log_nonneg (degree_one _))
  have u := mul_le_mul_of_nonneg_left (mul_le_mul j.2 k.2 q.le (p.le.trans j.2)) z
  rw [paid,one_mul,fee,pow_two]
  linarith only [u,adjusted_nn a one_pos p q]

#print axioms span_anti
#print axioms spread_far
#print axioms budget_nn
#print axioms floor
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
