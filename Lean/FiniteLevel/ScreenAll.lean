import ScreenAdaptive
/-!
# Uniform signed bounds without an upper volume restriction, and when the radius shrinks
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
variable {β α C D : ℝ} {k : ℤ} {m n : ℕ}
variable {I : Type} {f : Filter I} {W : I → Shape} {b : I → ℝ}

theorem adaptive_control (k : ℤ) (n : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, EvenBox N → Control N β k (order n N β) n := by
  obtain ⟨D,p⟩ := prices (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop ((k.natAbs:ℝ)*curvatureCost),
    adjusted_payment k D n,small_request n] with β u w e a N h
  exact sufficient_control h p u (sub_nonneg.mpr w) (e N) a.1 a.2

theorem all_volumes (k : ℤ) (n : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, EvenBox N → ∀ (i : Axis) (L : List (Layer N i)),
      ‖regular β k (adjusted n N β) (Layer.eval L) - expectation β k (Layer.eval L)‖ ≤
        24 / β^(4*n+2) := by
  filter_upwards [adaptive_control k n] with β z N h i L using (z N h).estimate L

structure Slow (W : I → Shape) (b : I → ℝ) (f : Filter I) : Prop where
  even : ∀ᶠ j in f, EvenBox (W j)
  grows : Tendsto b f atTop
  small : Tendsto (fun j => log (BulkFree.volume (W j)) / b j) f (𝓝 0)

theorem Slow.shrinks (h : Slow W b f) (n : ℕ) :
    Tendsto (fun j => adjusted n (W j) (b j)) f (𝓝 0) := by
  have v := h.grows.eventually (eventually_gt_atTop 1)
  have y := ((radius_zero (n+1)).comp h.grows).add (h.small.const_mul 56)
  rw [mul_zero,add_zero] at y
  exact squeeze_zero' (v.mono fun j e => (radius_pos (order n (W j) (b j)) e).le)
    (v.mono fun j e => adjusted_le n _ e) y

theorem Slow.admissible (h : Slow W b f) (n : ℕ) :
    ∀ᶠ j in f, ∀ U : Field (W j), admitted (adjusted n (W j) (b j)) U ≠ 0 → Cap (1/30) U := by
  filter_upwards [h.grows.eventually (eventually_gt_atTop 1),
    (h.shrinks n).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < (1/30)^2 / 4))]
    with j a d U e
  exact admitted_cap (radius_pos (order n (W j) (b j)) a) (by norm_num) (by
    change adjusted n (W j) (b j) < _ at d
    unfold adjusted at d
    linarith) e

#print axioms adaptive_control
#print axioms all_volumes
#print axioms Slow.shrinks
#print axioms Slow.admissible

end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
