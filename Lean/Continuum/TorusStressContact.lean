import TorusStressMark
/-! The exact splitting at a varying multiplier, including the anisotropy of the physical rectangle. -/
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

def contact (q : Mesh 1) (k : ℤ) (t : ℝ) :=
  (strain q.sides k (beta 1 q.a*t) + cost q.sides k (beta 1 q.a*t) -
    volumeRatio q * cost (cube q.ref) k (beta 1 q.a*t)) / t

lemma contact_unit (q : Mesh 1) (k : ℤ) : contact q k 1 = remainder k q := by
  rw [contact,mul_one,div_one,remainder]

theorem splitting (q : Mesh 1) (k : ℤ) (p : 0 < t) :
    3 * (∏ i, lengths q i) * mark q k t + contact q k t = -2 * drive q k t := by
  let b := beta 1 q.a*t
  have y := oriented (cube q.ref) k b
  rw [cube_strain,add_zero] at y
  have f := congrArg (volumeRatio q * ·) y
  rw [mul_add,← mul_assoc,← mul_assoc,mul_comm (volumeRatio q) 3,mul_assoc 3,
    cube_vol] at f
  apply mul_right_cancel₀ p.ne'
  rw [add_mul,mul_assoc 3,mul_assoc 3,mark_formula,contact,div_mul_cancel₀ _ p.ne',drive]
  dsimp only [b] at f
  linear_combination oriented q.sides k (beta 1 q.a*t) - f

theorem contact_cont (q : Mesh 1) (k : ℤ) (p : 0 < t)
    (m : ContinuousAt (mark q k) t) : ContinuousAt (contact q k) t := by
  have d := (continuousAt_const (y:=(-2:ℝ))).mul (bend_deriv q k p).continuousAt
  apply (d.sub (continuousAt_const (y:=3*(∏ i, lengths q i)) |>.mul m)).congr
  filter_upwards [lt_mem_nhds p] with u a
  simp only [Pi.sub_apply,Pi.mul_apply]
  linarith [splitting q k a]

end YMCS.Marked.Stress
end
