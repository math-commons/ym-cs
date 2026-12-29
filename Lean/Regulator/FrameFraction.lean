import RawFrameCheck
import ProjectiveLink
import LocalLogChart

open Matrix Filter Topology
open scoped ContDiff
namespace YMCS.Torus.Vacuum.RawFrame
noncomputable section
open Prediction
variable (b v : Angular.R) (i : Axis)

def fraction (b y : Angular.R) (i : Axis) :=
  (b i + (y i + cross y b i))/(1-dot y b)

lemma coord_prod (y : Angular.R) :
    Angular.get (curve y 1 * curve b 1) i = fraction b y i := by
  change Ward.Link.coord ((curve y 1).val * (curve b 1).val) i = _
  rw [Ward.Link.normalized,Ward.Link.normalized,smul_mul_assoc,mul_smul_comm,
    Ward.Link.same _ _ (Ward.Link.nz _ _),Ward.Link.same _ _ (Ward.Link.nz _ _),product]
  fin_cases i <;> simp [Ward.Link.coord,color,algebra,one_apply,fraction,div_eq_mul_inv] <;> ring

lemma move_read :
    ∀ᶠ y : Angular.R in 𝓝 0, ∀ i,
      Angular.get (Angular.put y * curve b 1) i = fraction b (Angular.test y) i := by
  filter_upwards [Angular.put_limit.eventually Angular.back] with y h i
  have q := coord_prod b i (Angular.test y)
  change curve (Angular.test y) 1 = Angular.put y at h
  rwa [h] at q

lemma smooth :
    ContDiffAt ℝ ω (fun y => fraction b y i) 0 := by
  unfold fraction
  have n : (1:ℝ) - dot (0:Angular.R) b ≠ 0 := by simp [dot]
  refine ContDiffAt.div ?_ ?_ n
  · fin_cases i <;> simp [cross] <;> fun_prop
  unfold dot
  fun_prop

lemma along (t : ℝ) :
    fraction b (t • v) i = (b i+t*(v i + cross v b i))/(1-t*dot v b) := by
  unfold fraction
  congr 1
  · fin_cases i <;> simp [cross] <;> ring
  simp [dot]
  ring

end
end YMCS.Torus.Vacuum.RawFrame
