import TorusStressCurve
/-! Continuum relative-coupling derivative expressed entirely in thermal forces. -/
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


def ray (P : Period → ℝ) (L : Period) (t : ℝ) := P (fun j => L j/t)

def radial (P : Period → ℝ) (L : Period) (t : ℝ) :=
  let J := force (rect P)
  let (s,x,y) := (L 2/t,L 0/t,L 1/t)
  (-L 2/t^2)*J s x y + (-L 0/t^2)*J x y s + (-L 1/t^2)*J y s x

def stress (P : Period → ℝ) (L : Period) (t : ℝ) :=
  radial P L t - (∏ j, L j) * radial P (fun _ => 1) t

lemma eta_cell (L : Period) : cell (L 2) (L 0) (L 1) = L := by
  funext i
  fin_cases i <;> rfl

lemma Regular.ray_at (h : Regular P) (e : L ∈ sizes) (p : 0 < t) :
    HasDerivAt (ray P L) (radial P L t) t := by
  have d (r : ℝ) : HasDerivAt (fun v => r/v) (-r/t^2) t := by
    simpa [Pi.div_def] using (hasDerivAt_const t r).div (hasDerivAt_id' t) p.ne'
  have a := h.curve (div_pos (e 2) p) (div_pos (e 0) p) (div_pos (e 1) p)
    (d (L 2)) (d (L 0)) (d (L 1))
  refine a.congr_of_eventuallyEq (.of_forall fun v => ?_)
  exact congrArg P (eta_cell (fun i => L i/v)).symm

theorem Regular.pressure_at (h : Regular P) (e : L ∈ sizes) (p : 0 < t) :
    HasDerivAt (pressure P L) (stress P L t) t :=
  (h.ray_at e p).sub ((h.ray_at (L:=fun _ => 1) (fun _ => one_pos) p).const_mul _)

end YMCS.Marked.Stress
end
