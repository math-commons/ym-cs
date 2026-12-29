import TorusStressCompare
/-! Remove the explicit multiplier from the local insertion before differentiating. -/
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

def point (N : Shape) (k : ℤ) (β : ℝ) :=
  (baseMean β k (0 : Site N) (diag 0)).re

lemma axial_point (N : Shape) (k : ℤ) (β : ℝ) :
    axial N k β = β * point N k β := by
  simp [axial,pull_target,point,Complex.mul_re]

def mark (q : Mesh 1) (k : ℤ) (t : ℝ) :=
  beta 1 q.a / q.a^3 *
    (point q.sides k (beta 1 q.a * t) - point (cube q.ref) k (beta 1 q.a * t))

theorem mark_unit (q : Mesh 1) (k : ℤ) : mark q k 1 = firstReal k q := by
  rw [mark,mul_one]
  change _ = (axial q.sides k (beta 1 q.a) - axial (cube q.ref) k (beta 1 q.a))/q.a^3
  rw [axial_point,axial_point]
  ring

theorem mark_formula (q : Mesh 1) (k : ℤ) (t : ℝ) :
    (∏ i, lengths q i) * mark q k t * t =
      Fintype.card (Site q.sides) *
        (axial q.sides k (beta 1 q.a*t) - axial (cube q.ref) k (beta 1 q.a*t)) := by
  have h := q.pos
  rw [box_vol,mark,axial_point,axial_point]
  field_simp

end YMCS.Marked.Stress
end
