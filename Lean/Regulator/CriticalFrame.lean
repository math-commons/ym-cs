import FieldInterior
import TransportCritical
import RawFrameChange
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open ScoreRows
lemma grad_zero {x : Space2 l M} {a : Space M} :
    grad l M β τ A (a,x) = 0 ↔
      fderiv ℝ (fun z => ScoreRows.energy l M β τ A (a,z)) x = 0 := by
  rw [grad,map_eq_zero_iff _ (LinearIsometryEquiv.injective _)]
  rfl

theorem rotate_critical {x : Space2 l M} {a c : Space M}
    (p : 0 < d) (g : Frames M) (v : lift c = rotate g (lift a))
    (z : Front (movedFrame g x)) (u : Small d (rawPoint x)) (w : Small d (movedFrame g x))
    (old : Matches A d) (e : grad l M β τ A (a,x) = 0) :
    grad l M β τ A (c,frameMap g x) = 0 := by
  have rev : Front (movedFrame g⁻¹ (frameMap g x)) := by
    rw [inverse_frame g z]
    exact front_lift _
  have b := inverse_pair g⁻¹ rev
  rw [inv_inv] at b
  rw [grad_zero] at e ⊢
  refine transport ((frame_at g z).differentiableAt (by simp))
    ((frame_at _ rev).differentiableAt (by simp)) (inverse_pair g z) b ?_ e
  filter_upwards [inside p (raw_regular x) u,inside p (moved_regular g x) w,
    front_open (moved_regular g x) z] with y j k f
  have t := old _ _ j k
  simp only [Function.comp_apply,ScoreRows.energy,testCost,charge,frame_read g f,
    movedFrame,v,equal_distance,t]

end
end YMCS.Torus.Vacuum.Slice.Continuation
