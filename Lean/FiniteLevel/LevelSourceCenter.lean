import LevelSourceGradient
import Mathlib.Topology.MetricSpace.Contracting
/-!
# A stationary point inside the source budget, uniform in the number of coordinates
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
open Metric
open scoped NNReal

theorem center (hr : 0 < r) (hn : 0 ≤ ε) (hs : ε ≤ 1/4)
    (h : ∀ e, bill T e ≤ ε) (hp : ‖p‖ ≤ ε*r) :
    ∃ q, ‖q‖ ≤ r ∧ ‖q‖ ≤ 3*ε*r ∧ p + grad T q = q := by
  let F : Vec ι → Vec ι := fun x => p + grad T x
  let K : Set (Vec ι) := closedBall 0 r
  have inb {x : Vec ι} : x ∈ K ↔ ‖x‖ ≤ r := by simp [K]
  have est (x : Vec ι) (hx : x ∈ K) : ‖F x‖ ≤ 3*ε*r :=
    (norm_add_le _ _).trans (by linarith [size T h hn hr (inb.mp hx)])
  have m : Set.MapsTo F K K := fun x hx => inb.mpr ((est x hx).trans (by nlinarith))
  let k : ℝ≥0 := ⟨2*ε,by positivity⟩
  have cc : ContractingWith k (m.restrict F K K) := by
    refine ⟨show 2*ε < (1:ℝ) from by linarith,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (p + grad T x.val) (p + grad T y.val) ≤ 2*ε * dist x.val y.val
    rw [dist_add_left,dist_eq_norm_sub,dist_eq_norm_sub]
    exact contract T h hn (inb.mp x.property) (inb.mp y.property)
  obtain ⟨q,hq,e,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete m cc
    (inb.mpr (by simpa using hr.le : ‖(0 : Vec ι)‖ ≤ r)) (edist_ne_top _ _)
  have g : F q = q := e
  exact ⟨q,inb.mp hq,g ▸ est q hq,g⟩

#print axioms center

end Source

end YMCS.Level.PureGuard
