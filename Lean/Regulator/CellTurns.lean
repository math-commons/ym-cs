import CellSymmetry
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {s a b : ℕ} {f : Probe}


def repeatX (r i : ℕ) (f : Probe) := relabel first (expand r 2 i f)
def last (r i : ℕ) (f : Probe) := relabel second (expand r 2 i f)

theorem back_second (f : Probe) (k : ℕ) :
    cost β K j (2*(r+1)) a b (expand r 2 1 (last r k f)) =
    cost β K j b a (2*(r+1)) (expand r 2 k (expand r 1 1 f)) := by
  rw [switch_second,last,rename_expand]
  have e : relabel second (relabel second (expand r 2 k f)) = expand r 2 k f :=
    undo second _
  rw [e,show second 2 = 1 from rfl,commute (by decide : (1:Axis) ≠ 2)]

theorem back_first (f : Probe) (i : ℕ) :
    cost β K j (2*(r+1)) a b (expand r 2 1 (expand r 1 1 (repeatX r i f))) =
    cost β K j a (2*(r+1)) b (expand r 2 i (expand r 0 1 (expand r 1 1 f))) := by
  rw [switch_first,repeatX,rename_expand,rename_expand]
  have e : relabel first (relabel first (expand r 2 i f)) = expand r 2 i f :=
    undo first _
  rw [e,show first 2 = 0 from rfl,show first 1 = 1 from rfl,
    commute (by decide : (1:Axis) ≠ 2),commute (by decide : (0:Axis) ≠ 2)]

lemma last_test (p : 0 ≤ β) (f : Probe) (r : ℕ) :
    cost β K j s a b (expand r 2 1 (expand r 0 1 (expand r 1 1 f))) ≤
    cost β K j s a b f :=
  (price_dom p _).trans ((price_dom p _).trans (price_dom p _))

end Chart

end Bridge

end
end YMCS.Torus
