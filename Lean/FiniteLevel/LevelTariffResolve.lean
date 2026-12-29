import LevelTariffRows
/-!
# Scaling the cutoff displacement and the Gaussian correction together
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Tariff
open Quantity
open Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
open Slice Forest Comparison.Window
variable {l : ℕ+} {M : Shape} {P : Modes l M → ℂ} {z : ℂ}
  (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure] {b : ℝ}
variable {x : ℝ}
theorem solve (h : Source.Budget ε) (pos : 0 < x) (low : x ≤ 1/2) (hr : 0 < r)
    (b : ∀ e, bill T e ≤ x*ε) (hp : ‖p‖ ≤ x*ε*r) :
    ∃ (q : Vec ι) (hq : ‖q‖ ≤ r) (C η : ℝ),
      p + grad T q = q ∧ Small (realDir q) (imagDir q) r C η ∧
      ∀ e, 4 * Station.row (expand T hq) e + 4 * Cut.price C η ≤ x/1048576 := by
  obtain ⟨C,η,k,n,d,w,h₁⟩ := h.ready
  have l := mul_le_mul_of_nonneg_left h.top pos.le
  obtain ⟨q,hq,y,e⟩ := Source.center T hr (mul_pos pos h.pos).le (by linarith) b hp
  have m : C*(x*η) ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_left d pos.le]
  refine ⟨q,hq,C,x*η,e,⟨k,(mul_pos pos n).le,m,?_⟩,?_⟩
  · intro i
    have a : 12*(x*ε) ≤ x*η := by linarith [mul_le_mul_of_nonneg_left h₁ pos.le]
    exact (directions q i).trans (by nlinarith [mul_le_mul_of_nonneg_right a hr.le])
  intro i
  have a : Station.row (expand T hq) i ≤ x*ε := b i
  have s : Cut.price C (x*η) = x*Cut.price C η := by unfold Cut.price; ring
  rw [s]
  linarith [mul_le_mul_of_nonneg_left w pos.le]

#print axioms solve

end Tariff

end YMCS.Level.PureGuard
