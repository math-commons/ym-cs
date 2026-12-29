import CapSchedule
/-!
# Two combinations of shrinking-cap readings on one spatial square
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open ConvexMesh SingleCut

def multiplicityLog (F : Logs) := headLog (readings F)

namespace Schedule
variable (B : Schedule) (a : Even B.H) (l : ℕ)
include a

lemma multiplicity_limit :
    Tendsto (fun j => multiplicityLog (B.regularLogs l j) - multiplicityLog (B.logs l j))
      atTop (𝓝 0) := by
  have h := ((B.regular_limit a l (1,4,4)).const_mul 2).sub (B.regular_limit a l (2,4,4))
  rw [mul_zero,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  unfold multiplicityLog headLog readings
  ring

lemma drop_limit :
    Tendsto (fun j => timeLoss (B.regularLogs l j) 4 4 - timeLoss (B.logs l j) 4 4)
      atTop (𝓝 0) := by
  have h := ((B.regular_limit a l (4,4,4)).sub
    ((B.regular_limit a l (2,4,4)).const_mul 3)).add ((B.regular_limit a l (1,4,4)).const_mul 2)
  simp only [mul_zero,sub_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  unfold timeLoss
  ring
end Schedule

lemma pass_upper {f g : ℕ → ℝ} {A B : ℝ} (u : Tendsto (fun j => f j - g j) atTop (𝓝 0))
    (h : A < B) : ∀ᶠ j in atTop, f j ≤ A → g j ≤ B := by
  filter_upwards [u.eventually (lt_mem_nhds (sub_neg.mpr h))] with i p
  intro v
  linarith

#print axioms Schedule.multiplicity_limit
#print axioms Schedule.drop_limit
#print axioms pass_upper

end FiveBox
end YMCS.Marked.FiniteLevel
