import QuaternionFrame
import ConstantSites
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Prediction Germ
noncomputable section
variable {M : Shape}


abbrev FrameSpace (M : Shape) := Site M → ℂ × ℂ
abbrev EdgeSpace (M : Shape) := Site M × Axis → Color → Color → ℂ

def interlink (U V : Field M) : FrameSpace M →ₗ[ℝ] EdgeSpace M where
  toFun z e := pairQ (z e.1) * (U e).val - (V e).val * pairQ (z (step e.1 e.2))
  map_add' x y := by
    funext e
    simp only [Pi.add_apply,map_add,add_mul,mul_add,add_sub_add_comm]
    rfl
  map_smul' c x := by
    funext e
    simp only [Pi.smul_apply,map_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
    rfl

variable {U V : Field M}

theorem null_interlink (z : FrameSpace M) : interlink U V z = 0 ↔
    ∀ e, pairQ (z e.1) * (U e).val = (V e).val * pairQ (z (step e.1 e.2)) := by
  rw [funext_iff]
  exact forall_congr' fun _ => sub_eq_zero

lemma interlink_det {z : FrameSpace M} (h : interlink U V z = 0) (x y : Site M) :
    (pairQ (z x)).det = (pairQ (z y)).det := by
  refine sites_equal (fun p => (pairQ (z p)).det) ?_ _ _
  intro p i
  have a := congrArg Matrix.det ((null_interlink z).mp h (p,i))
  rw [det_mul,det_mul,(mem_specialUnitaryGroup_iff.mp (U (p,i)).property).2,
    (mem_specialUnitaryGroup_iff.mp (V (p,i)).property).2,mul_one,one_mul] at a
  exact a.symm

end
end YMCS.Torus.Vacuum.Slice.Continuation
