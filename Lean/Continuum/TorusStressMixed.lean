import TorusStressMark
/-! The derivative of the unit-normalized first mark is a difference of mixed connected covariances. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}

def mixed (N : Shape) (k : ℤ) (β : ℝ) :=
  (pair β k (baseY (0 : Site N) (diag 0)) heatSource).re

def mixedDiff (q : Mesh 1) (k : ℤ) (t : ℝ) :=
  mixed q.sides k (beta 1 q.a*t) - mixed (cube q.ref) k (beta 1 q.a*t)

def feedback (q : Mesh 1) (k : ℤ) (t : ℝ) :=
  16 * mixedDiff q k t / q.a^5

lemma mixed_deriv (N : Shape) (k : ℤ) (p : 0 < β) :
    HasDerivAt (point N k) (mixed N k β) β :=
  derivative_real k (base_cont _ _) p.le

lemma mixed_cont (N : Shape) (k : ℤ) (p : 0 < β) :
    ContinuousAt (mixed N k) β := by
  have v := base_cont (0 : Site N) (diag 0)
  have w := heat_cont N
  have e := avg_cont (f:=fun U : Field N => baseY 0 (diag 0) U * heatSource U) k
    (v.mul w) p.le
  exact Complex.continuous_re.continuousAt.comp
    (e.sub ((avg_cont k v p.le).mul (avg_cont k w p.le)))

theorem mark_deriv (q : Mesh 1) (k : ℤ) (p : 0 < t) :
    HasDerivAt (mark q k) (feedback q k t) t := by
  have d (N : Shape) := (mixed_deriv N k (mul_pos (beta_pos q) p)).comp t
    ((hasDerivAt_id' t).const_mul (beta 1 q.a))
  unfold mark
  convert ((d q.sides).sub (d (cube q.ref))).const_mul (beta 1 q.a/q.a^3) using 1 <;> try rfl
  unfold feedback mixedDiff
  simp only [beta,mul_one]
  ring

theorem feedback_cont (q : Mesh 1) (k : ℤ) (p : 0 < t) :
    ContinuousAt (feedback q k) t := by
  have v (N : Shape) : ContinuousAt (fun u => mixed N k (beta 1 q.a*u)) t :=
    (mixed_cont N k (mul_pos (beta_pos q) p)).comp (continuousAt_const.mul continuousAt_id)
  exact (continuousAt_const.mul ((v _).sub (v _))).div_const _

end YMCS.Marked.Stress
end
