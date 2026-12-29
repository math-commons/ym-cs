import TorusStressLower
import TorusStressReverse
/-! Allow either sign and any fixed nonzero scaling of the measurements. -/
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

variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}
variable {G : ι → ℝ → ℝ}

def weight (a : ℝ) (F : ι → ℝ → ℝ) := fun i u => a * F i u

lemma Primitive.weighted (p : Primitive B F) (a : ℝ) :
    Primitive (weight a B) (weight a F) := fun i u h => (p i u h).const_mul _

lemma MeanLimit.scaled (w : MeanLimit l B z) (a : ℝ) :
    MeanLimit l (weight a B) (a*z) := by
  obtain ⟨f,d,u⟩ := w
  exact ⟨fun t => a*f t,d.const_mul _,u.mono fun _ e => e.const_mul _⟩

lemma undo_weight (e : a ≠ 0) :
    Tendsto (fun i => a*M i) l (𝓝 (a*z)) ↔ Tendsto M l (𝓝 z) := by
  refine ⟨fun v => ?_,fun v => v.const_mul _⟩
  simpa only [mul_div_cancel_left₀ _ e] using v.div_const a

theorem MeanLimit.by_lower (w : MeanLimit l B z) (p : Primitive B F) (d : Primitive F G)
    (e : a ≠ 0) (r : Lower l (weight a G)) : Tendsto (fun i => F i 1) l (𝓝 z) :=
  (undo_weight e).mp ((w.scaled a).read ((r.control (d.weighted _)).pinch (p.weighted _)))

end YMCS.Marked.Stress
end
