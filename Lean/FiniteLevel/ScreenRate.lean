import ScreenResponse
/-!
# One estimate uniform over all layer lists on each sufficiently fine grid
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
open LocalDet Near Vacuum.Forest MomentCap
variable {β : ℝ} {k : ℤ} {m n : ℕ}

structure Control (N : Shape) (β : ℝ) (k : ℤ) (m n : ℕ) : Prop extends Ready N β k m n where
  layers : ∀ (i : Axis) (L : List (Layer N i)) (P : Field N → ℂ) (x : ℝ), Cost P x →
    ‖regular β k (radiusAt m β) (fun U => Layer.eval L U * P U) -
      expectation β k (fun U => Layer.eval L U * P U)‖ ≤ 4 * residue (request n β) * x

lemma control {W : ℕ → Shape} {b : ℕ → ℝ} (t : Refinement W b) (l : ℤ) (v : n ≤ m) :
    ∀ᶠ j in atTop, Control (W j) (b j) l m n := by
  obtain ⟨D,p⟩ := prices (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C,c⟩ := t.size
  filter_upwards [ready t l v,c,t.grows.eventually (eventually_ge_atTop ((l.natAbs:ℝ)*curvatureCost)),
    t.grows.eventually (payment v l D C)] with j a b w h
  exact ⟨a,fun _ L _ _ e => comparison a.even p a.beta.le (sub_nonneg.mpr w) (h _ b)
    (radius_pos _ a.beta) a.close L e⟩

theorem Control.estimate (h : Control N β k m n) (L : List (Layer N i)) :
    ‖regular β k (radiusAt m β) (Layer.eval L) - expectation β k (Layer.eval L)‖ ≤
      24 / β^(4*n+2) := by
  have t := h.layers i L _ _ (Cost.scalar N 1)
  simp only [mul_one,norm_one] at t
  have e := residue_small h.small
  rw [request,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans h.beta)] at e
  refine t.trans ?_
  rw [request,div_eq_mul_inv]
  linarith only [e]

#print axioms control
#print axioms Control.estimate
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
