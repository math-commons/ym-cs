import TorusStressMark
/-! The two auxiliary reference terms coincide exactly under a change of lattice scale. -/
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

theorem mark_regrid (q : Mesh 1) (k : ℤ) (p : 0 < t)
    (w : 2 * (q.a * Replicas.factor t) ≤ 1) :
    mark q k t = (firstReal k (mainBox q t) - firstReal k (oldBox q t))/t^4 := by
  have g := q.pos
  have c : (roundAt q t).a = q.a/t := by
    rw [(roundAt q t).exact_small w,Replicas.factor,if_pos p,div_eq_mul_inv]
  have e : beta 1 (roundAt q t).a = beta 1 q.a * t := by
    rw [c,beta,beta,mul_one,mul_one]
    field_simp
  rw [← mark_unit,← mark_unit]
  simp only [mark,mainBox,oldBox,e,mul_one]
  rw [c]
  field_simp
  ring

def pointRay (P : Period → ℝ) (L : Period) (t : ℝ) :=
  (ray P L t - ray P (fun _ => 1) t) / t^4

def PointData (k : ℤ) (P : Period → ℝ) : Prop :=
  ∀ L ∈ sizes, Tendsto (firstReal k) (approach thermalNode L) (𝓝 (P L))

lemma point_data (v : FirstEstimate k) : ∃ P, PointData k P := by
  have a (L : Period) : ∃ z, L ∈ sizes →
      Tendsto (firstReal k) (approach thermalNode L) (𝓝 z) := by
    by_cases e : L ∈ sizes
    · obtain ⟨z,b⟩ := v L e
      exact ⟨z,fun _ => b⟩
    exact ⟨0,fun y => (e y).elim⟩
  exact Classical.axiomOfChoice a

end YMCS.Marked.Stress
end
