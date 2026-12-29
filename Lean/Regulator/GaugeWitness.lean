import GaugeEquations
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Prediction Germ
noncomputable section
variable {M : Shape}


def Equivalent (U V : Field M) := ∃ g, V = rotate g U

theorem gauge_kernel (U V : Field M) :
    Equivalent U V ↔ ∃ z, z ≠ 0 ∧ interlink U V z = 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    let z : FrameSpace M := fun p => ((g p).val 0 0,(g p).val 0 1)
    have id (p : Site M) : pairQ (z p) = (g p).val := pair_recovers _
    refine ⟨z,?_,(null_interlink z).mpr ?_⟩
    · intro h
      have r := congrArg Matrix.det (id 0)
      rw [h,Pi.zero_apply,map_zero,det_zero,
        (mem_specialUnitaryGroup_iff.mp (g 0).property).2] at r
      exact zero_ne_one r
    intro e
    rw [id,id]
    exact congrArg Subtype.val (show g e.1 * U e =
      rotate g U e * g (step e.1 e.2) by simp [rotate])
  rintro ⟨z,h,k⟩
  obtain ⟨p,hp⟩ : ∃ p, z p ≠ 0 := Function.ne_iff.mp h
  have pos (x : Site M) : 0 < (pairQ (z x)).det.re := by
    rw [interlink_det k x p]
    exact pair_pos hp
  let g : Frames M := fun x => ⟨_,pair_normalize (pair_form (z x)) (pos x)⟩
  refine ⟨g,?_⟩
  funext e
  unfold rotate
  apply eq_mul_inv_iff_mul_eq.mpr
  apply Subtype.ext
  change (V e).val * (g (step e.1 e.2)).val = (g e.1).val * (U e).val
  dsimp only [g]
  rw [Matrix.mul_smul,Matrix.smul_mul,(null_interlink z).mp k e]
  simp only [Prediction.size,interlink_det k (step e.1 e.2) e.1]

end
end YMCS.Torus.Vacuum.Slice.Continuation
