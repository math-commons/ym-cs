import BellRadius
/-!
# Coefficient comparison for the two centered logarithms in a common disk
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

def contrast (N M : Shape) (k : ℤ) (β h : ℝ) (z : ℂ) :=
  logTr M k β h z - volumeRate N M * logTr N k β h z

lemma common (u : Control N k β h 1) (v : Control M k β h R) (j : 1 ≤ R)
    (a : volumeRate N M ≤ 2) : Micro.Disk (contrast N M k β h) (1/32) := by
  have d (x : ℂ) (l : ‖x‖ ≤ 1/32) : ‖x‖ ≤ R/32 := by linarith
  refine ⟨by norm_num,fun x l => (v.log_disk.smooth x (d x l)).sub
    ((u.log_disk.smooth x l).const_mul _),?_⟩
  intro x l
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (rate_pos N M).le]
  linarith only [v.logs (d x l),mul_le_mul a (u.logs l) (norm_nonneg _) (by norm_num)]

lemma coefficient (u : Control N k β h 1) (v : Control M k β h R) (d : ℕ) :
    Micro.coef (contrast N M k β h) (1/32) d =
      Micro.coef (logTr M k β h) (1/32) d -
      volumeRate N M * Micro.coef (logTr N k β h) (1/32) d := by
  have a := Physical.analytic u.log_disk d
  have b := Physical.analytic v.log_disk d
  unfold Micro.coef contrast
  rw [iteratedDeriv_fun_sub b (contDiffAt_const.mul a),iteratedDeriv_const_mul _ a]
  ring

theorem Window.matching (w₁ : Window lmt W k b g) (q : Family lmt W b L)
    (v : Family lmt U b H) (j : 1 ≤ R) (a : amount H / amount L ≤ 1)
    (y : ∀ᶠ i in lmt, Control (U i) k (b i) (g i) R) :
    Micro.Vanishing lmt (fun i => contrast (W i) (U i) k (b i) (g i)) (fun _ => 1/32) := by
  constructor
  · filter_upwards [w₁.control q,y,
      (q.rate_limit v).eventually (gt_mem_nhds (show amount H / amount L < 2 by linarith))]
      with i s t e
    exact common s t j e.le
  intro t p _ ε e
  let x := 1/32*t
  filter_upwards [q.good,(shifted q w₁.scale x).good,
    Metric.tendsto_nhds.mp (w₁.excess_limit q v a x) _ e] with i s m b
  refine ⟨(t:ℂ),by rw [Complex.norm_real,Real.norm_of_nonneg p.le],?_⟩
  rw [contrast,← Complex.ofReal_mul,log_real _ _ s.2.pos m.2.pos.le,log_real _ _ s.2.pos m.2.pos.le,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rwa [Real.dist_eq,sub_zero] at b

#print axioms common
#print axioms coefficient
#print axioms Window.matching
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
