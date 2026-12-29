import LevelStationStart
/-!
# Matching the full Jacobian and the displaced density at the final endpoint
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Station
open YMCS.Torus YMCS.Torus.Vacuum
open Cut
variable {ι α γ : Type} {r C η : ℝ} {u v : ι → Colour.Triple}
  {hr : 0 < r}
variable [Fintype ι] (T : Blocks ι α r) (s : Small u v r C η)
variable [Fintype α]
def jac (u v : ι → Colour.Triple) (hr : 0 < r) (x : ι → Colour.Triple) :=
  ∑ i, logJ (path u v hr i) (x i)

include s in
theorem cancel (hr : 0 < r) (x : ι → Colour.Triple) :
    (∏ i, (1+(path u v hr i).slope (x i))) = Complex.exp (jac u v hr x) := by
  rw [jac,Complex.exp_sum]
  exact prod_congr rfl fun i _ => (small_log Cut.inject hr s.cap (s.size i) s.small _).2.symm

theorem charges (hr : 0 < r) (x : ι → Colour.Triple) :
    (∑ i, Cut.fee three (path u v hr i) (x i)) =
      energy (realIn x) - energy (move u v hr x) + jac u v hr x := by
  simp only [Cut.fee,sum_add_distrib,sum_sub_distrib]
  rfl

open Slice Forest Comparison.Window Angular
variable {l : ℕ+} {M : Shape} {a b : Free l M → Colour.Triple}
    (U : Blocks (Free l M) α r) (p : Small a b r C η)

theorem finish (hr : 0 < r) (c : ℂ) (x : Modes l M) (hx : ∀ i, ‖x i‖ ≤ r) :
    density U (source a b) c (fun i => (path a b hr i).motion 1 (x i)) *
      (∏ i, (1+(path a b hr i).slope (x i))) =
    Complex.exp (c+energy (source a b)) *
      Bend.weight (fun X => ∑ j, (combined U p hr).f j X) x := by
  have e : (fun i => (path a b hr i).motion 1 (x i)) - source a b = move a b hr x := rfl
  rw [density,exponent,e,cancel p hr,weight_eq,value U p hr x hx,charges,
    ← Complex.exp_add,← Complex.exp_add,mass]
  congr 1
  ring

#print axioms cancel
#print axioms finish

end Station

end YMCS.Level.PureGuard
