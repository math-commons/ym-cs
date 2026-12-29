import LevelSourceExact
/-!
# A universal smallness threshold independent of level, shape and cutoff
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
structure Budget (ε : ℝ) : Prop where
  pos : 0 < ε
  top : ε ≤ 1/8388608
  ready : ∃ C η : ℝ, Cut.Bounded Colour.Triple C ∧ 0 < η ∧ C*η ≤ 1/2 ∧
    4*Cut.price C η ≤ 1/2097152 ∧ 12*ε ≤ η

theorem threshold : ∃ ε, Budget ε := by
  obtain ⟨C,η,g,p,t,f⟩ := allowance
  let ε := min (1/8388608) (η/12)
  have n : 0 < ε := by unfold ε; positivity
  exact ⟨ε,n,min_le_left _ _,C,η,g,p,t,f,
    by linarith [show ε ≤ η/12 from min_le_right _ _]⟩

theorem resolve (h : Budget ε) (hr : 0 < r)
    (b : ∀ e, bill T e ≤ ε) (hp : ‖p‖ ≤ ε*r) :
    ∃ (q : Vec ι) (hq : ‖q‖ ≤ r) (C η : ℝ),
      p + grad T q = q ∧ Small (realDir q) (imagDir q) r C η ∧
      ∀ e, 4 * Station.row (expand T hq) e + 4 * Cut.price C η ≤ 1/1048576 := by
  obtain ⟨C,η,k,n,d,w,h₁⟩ := h.ready
  have l := h.top
  obtain ⟨q,hq,y,e⟩ := center T hr h.pos.le (by linarith) b hp
  refine ⟨q,hq,C,η,e,⟨k,n.le,d,?_⟩,?_⟩
  · intro i
    exact (directions q i).trans (by nlinarith)
  intro i
  have a : Station.row (expand T hq) i ≤ ε := b i
  linarith

#print axioms threshold
#print axioms resolve

end Source

end YMCS.Level.PureGuard
