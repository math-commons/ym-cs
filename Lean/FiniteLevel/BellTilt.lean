import BellPair
/-!
# The linear term is forced by opposite real chords and convexity
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

lemma rate_pos (N M : Shape) : 0 < volumeRate N M := div_pos (frac_pos _ _) (frac_pos _ _)

lemma tilt_side (u : EvenBox N) (v : EvenBox M)
    (p : 0 < β) (a : 0 ≤ β-x*h) (b : 0 ≤ β+x*h)
    (d : volumeRate N M ≤ 2) (e : chord N k β (x*h) ≤ x^2/4) :
    -(x^2/2) ≤ diff N M k β h x + x*tilt N M k β h := by
  rw [← tilt_id]
  have i := excess_nn u k p.le a
  have j := excess_nn u k p.le b
  rw [chord_eq] at e
  have t := mul_le_mul_of_nonneg_right d i
  linarith [excess_nn v k p.le a]

theorem Window.slope (w₁ : Window lmt W k b g) (q : Family lmt W b L)
    (v : Family lmt U b H) (a : amount H / amount L ≤ 1) :
    Tendsto (fun i => tilt (W i) (U i) k (b i) (g i)) lmt (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have h := (q.rate_limit v).eventually (gt_mem_nhds (show amount H / amount L < 2 by linarith))
  have j : 0 < ε^2/4 := by positivity
  filter_upwards [q.good,v.parity,h,w₁.cost ε e,
    (shifted q w₁.scale ε).good,(shifted q w₁.scale (-ε)).good,
    Metric.tendsto_nhds.mp (diff_limit q v w₁.scale k ε) _ j,
    Metric.tendsto_nhds.mp (diff_limit q v w₁.scale k (-ε)) _ j] with i u z l c x y r s
  have p := x.2.pos
  have m := y.2.pos
  rw [neg_mul,sub_neg_eq_add] at m
  have t := tilt_side u.1 z u.2.pos p.le m.le l.le c
  have g' := tilt_side (h:=g i) (x:=-ε) (k:=k) u.1 z u.2.pos
    (by linarith) (by linarith) l.le (by
      rw [neg_sq,neg_mul,chord,← sub_eq_add_neg,sub_neg_eq_add]
      unfold chord at c
      linarith)
  simp only [Real.dist_eq,sub_zero] at r s ⊢
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ e.le
    linarith only [t,lt_of_le_of_lt (le_abs_self _) r,sq_pos_of_pos e]
  · apply lt_of_mul_lt_mul_left _ e.le
    linarith only [g',lt_of_le_of_lt (le_abs_self _) s,sq_pos_of_pos e]

theorem Window.excess_limit (w₁ : Window lmt W k b g) (q : Family lmt W b L)
    (v : Family lmt U b H) (a : amount H / amount L ≤ 1) (x : ℝ) :
    Tendsto (fun i => excess (U i) k (b i) (b i-x*g i) -
      volumeRate (W i) (U i)*excess (W i) k (b i) (b i-x*g i)) lmt (𝓝 0) := by
  have j := (diff_limit q v w₁.scale k x).add ((w₁.slope q v a).const_mul x)
  rw [mul_zero,add_zero] at j
  exact j.congr (fun i => (tilt_id _ _ _ _ _ _).symm)

#print axioms rate_pos
#print axioms tilt_side
#print axioms Window.slope
#print axioms Window.excess_limit
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
