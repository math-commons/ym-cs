import LevelSourceRow
/-!
# Contractivity without an ambient dimension factor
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
def grad (q : Vec ι) := dual (collect T (fun a => fderiv ℂ (T.f a) q))

theorem size (h : ∀ e, bill T e ≤ ε) (hn : 0 ≤ ε) (hr : 0 < r) (hq : ‖q‖ ≤ r) :
    ‖grad T q‖ ≤ 2*ε*r := by
  apply row T h hn hr.le
  intro a
  exact (T.ctrl a).first (by linarith)

theorem subtract (q p : Vec ι) : grad T q - grad T p =
    dual (collect T (fun a => fderiv ℂ (T.f a) q - fderiv ℂ (T.f a) p)) := by
  funext i j
  simp only [grad,dual,collect,Pi.sub_apply,_root_.sum_apply,
    ContinuousLinearMap.comp_apply,_root_.sub_apply,sum_sub_distrib]

theorem contract (h : ∀ e, bill T e ≤ ε) (hn : 0 ≤ ε) (hq : ‖q‖ ≤ r) (hp : ‖p‖ ≤ r) :
    ‖grad T q - grad T p‖ ≤ 2*ε*‖q-p‖ := by
  rw [subtract]
  exact row T h hn (norm_nonneg _) (fun a => (T.ctrl a).variation hp hq)

#print axioms size
#print axioms contract

end Source

end YMCS.Level.PureGuard
