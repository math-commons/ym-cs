import JointBudget
/-!
# Apply the joint deficit before taking a spatial continuation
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

lemma local_sum (a : Short F j t) (o : j ≤ r) (v : t ≤ span (radius r)/8)
    (i : near r x) (h : near r y) : exp (paid F r t x y) ≤ degree j-1/4 := by
  have e := Bridge.span_anti o
  have b := a.adjusted_bound (by linarith) (x:=x) (y:=y)
    ⟨i.1,by linarith only [i.2,e]⟩ ⟨h.1,by linarith only [h.2,e]⟩
  have z : 0 ≤ rate r := mul_nonneg (by norm_num) (log_nonneg (degree_one _))
  have p : 0 < x := by linarith [i.1]
  have q : 0 < y := by linarith [h.1]
  have u := a.pos
  exact (exp_le_exp.mpr ((sub_le_self _ (show 0 ≤ rate r*(t*x*y) by positivity)).trans b)).trans_eq
    (exp_log (by linarith [degree_one j]))

theorem tiny (a : Short F j (aspect n/4)) (o : j ≤ r) (v : depth j r ≤ n)
    (i : near r x) (h : near r y) : |atSquare F r 1 x y| ≤ exp (-Recenter.total r (reach r)) := by
  obtain ⟨s,b⟩ := room o v
  obtain ⟨Y,w⟩ := (paid_trace a.trace r).lists (show 0 < x by linarith [i.1])
    (show 0 < y by linarith [h.1])
  have g : aspect n/4 ≤ 1 := by linarith [span_small (four r)]
  have k : degree j-1/4 ≤ degree r := by linarith [show degree j ≤ degree r by unfold degree; gcongr]
  have e := cool w a.pos g (local_sum a o s i h) (k.trans_eq (degree_cast r))
  rw [← degree_cast] at e
  exact e.trans (payment o b)

#print axioms local_sum
#print axioms tiny
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
