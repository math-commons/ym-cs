import BellHigher
/-!
# The first two derivatives of the centered partition logarithm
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

def speed (N : Shape) (k : ℤ) (β h : ℝ) := h^2 * fluctuation N k β

lemma along (N : Shape) (k : ℤ) (p : 0 < β) (b : 0 < β-t*h) :
    deriv (logTr N k β h) (t:ℂ) =
      ↑((Stencil.slope N k (β-t*h)-Stencil.slope N k β)*(-h)) := by
  have c : HasDerivAt (fun y : ℝ => β-y*h) (-h) t := by
    simpa using (((hasDerivAt_id' t).mul_const h).const_sub β)
  have r := ((Stencil.logarithmic N k b.le).comp t c).sub_const (value N k β)
  have y := r.sub ((c.sub_const β).mul_const (Stencil.slope N k β))
  have s : DifferentiableAt ℂ (logTr N k β h) (t:ℂ) := by
    refine (Complex.differentiableAt_log ?_).comp _ (entire N k β h _)
    rw [real_tr N k p b.le]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (exp_pos _))
  refine s.hasDerivAt.comp_ofReal.unique ?_
  rw [sub_mul,mul_comm (Stencil.slope N k β)]
  refine y.ofReal_comp.congr_of_eventuallyEq ?_
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds b)] with y a
  exact log_real N k p (le_of_lt a)

lemma first (N : Shape) (k : ℤ) (p : 0 < β) (h : ℝ) :
    deriv (logTr N k β h) 0 = 0 := by
  simpa using along (h:=h) (t:=0) N k p (by simpa using p)

lemma second_order (v : Control N k β h R) :
    iteratedDeriv 2 (logTr N k β h) 0 = ↑(speed N k β h) := by
  have c : HasDerivAt (fun y : ℝ => β-y*h) (-h) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const h).const_sub β)
  have p : 0 < β-0*h := by simpa using v.base
  have r := (((slope_derivative N k p).comp 0 c).sub_const (Stencil.slope N k β)).mul_const (-h)
  have m : DifferentiableOn ℂ (logTr N k β h) (Metric.ball 0 (R/32)) := by
    intro z j
    exact (v.log_disk.smooth _ (by simpa using (Metric.mem_ball.mp j).le)).differentiableWithinAt
  have s := (m.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self v.log_disk.pos))
  rw [iteratedDeriv_succ,iteratedDeriv_one,← Complex.ofReal_zero]
  rw [show speed N k β h = fluctuation N k (β-0*h)*(-h)*(-h) by simp [speed];ring]
  rw [← Complex.ofReal_zero] at s
  refine s.hasDerivAt.comp_ofReal.unique (r.ofReal_comp.congr_of_eventuallyEq ?_)
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds p)] with y a
  exact along N k v.base (show 0 < β-y*h from a)

#print axioms along
#print axioms first
#print axioms second_order
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
