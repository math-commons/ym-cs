import LoopTimeClip
/-!
# One site replacement inside an arbitrary product of parallel slice tests
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open MomentCap
variable {β d : ℝ} {k : ℤ} {m : ℕ} {i : Axis}
variable {A B : Layer N i}

def charge (m : ℕ) (β : ℝ) := 24 / β ^ (4*m+2)

lemma charge_small (m : ℕ) : Tendsto (charge m) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : 4*m+2 ≠ 0))

lemma regular_le (u : Layer.Control N β k m m) (L : List (Layer N i)) :
    ‖regular β k (radiusAt m β) (Layer.eval L)‖ ≤ 1 + charge m β := by
  have h := norm_le_norm_sub_add (regular β k (radiusAt m β) (Layer.eval L))
    (expectation β k (Layer.eval L))
  rw [add_comm]
  exact h.trans (add_le_add (u.estimate L) (Layer.expectation_bound u.even β k L))

theorem replace_layer (u : Layer.Control N β k m m) (L : List (Layer N i))
    (e : A.atSite i = B.atSite i) (h : 0 < d)
    (p : ∀ U, admitted (radiusAt m β) U ≠ 0 → ‖A.fn U - B.fn U‖ ≤ d) :
    ‖expectation β k (Layer.eval (A::L)) - expectation β k (Layer.eval (B::L))‖ ≤
      2 * charge m β + d * (1 + charge m β) := by
  let F := Layer.eval (A::L)
  let G := Layer.eval (B::L)
  let D := Layer.eval ((difference h e)::L)
  let R := regular (N:=N) β k (radiusAt m β)
  have q : R F - R G = d * R D := by
    refine regular_eq (radius_pos m u.beta) (Layer.continuous _) (Layer.continuous _) d ?_
    intro U a
    change A.fn U * Layer.eval L U - B.fn U * Layer.eval L U =
      d * (clipped d (A.fn U - B.fn U) * Layer.eval L U)
    rw [← sub_mul,← mul_assoc,← clip_recovers h (p U a)]
  have x : ‖R F - R G‖ ≤ d * (1 + charge m β) := by
    rw [q,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    exact mul_le_mul_of_nonneg_left (regular_le u _) h.le
  have v : ‖R F - expectation β k F‖ ≤ charge m β := u.estimate _
  have w : ‖R G - expectation β k G‖ ≤ charge m β := u.estimate _
  rw [norm_sub_rev] at v
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R F) _).trans ?_
  have y := norm_sub_le_norm_sub_add_norm_sub (R F) (R G) (expectation β k G)
  exact (add_le_add v (y.trans (add_le_add x w))).trans_eq (by ring)

variable {I : Type} {f : Filter I} {W : I → Shape} {b : I → ℝ}

theorem replacement (c : Tendsto b f atTop)
    (u : ∀ᶠ j in f, Layer.Control (W j) (b j) k m m)
    (A B : ∀ j, Layer (W j) i) (L : ∀ j, List (Layer (W j) i))
    (e : ∀ j, (A j).atSite i = (B j).atSite i)
    {r : I → ℝ} (s : Tendsto r f (𝓝 0))
    (p : ∀ᶠ j in f, ∀ U, admitted (radiusAt m (b j)) U ≠ 0 →
      ‖(A j).fn U - (B j).fn U‖ ≤ r j) :
    Tendsto (fun j => expectation (b j) k (Layer.eval (A j::L j)) -
      expectation (b j) k (Layer.eval (B j::L j))) f (𝓝 0) := by
  let d := fun j => |r j| + (b j)⁻¹
  have v := ((charge_small m).comp c)
  have t : Tendsto d f (𝓝 0) := by
    simpa only [d,Pi.inv_apply,abs_zero,zero_add] using s.abs.add c.inv_tendsto_atTop
  have y : Tendsto (fun j => 2 * charge m (b j) + d j * (1 + charge m (b j))) f (𝓝 0) := by
    simpa only [mul_zero,zero_mul,zero_add,Function.comp_def] using
      (v.const_mul 2).add (t.mul (v.const_add 1))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ y
  filter_upwards [u,p,c.eventually (eventually_gt_atTop 0)] with j a h q
  have g : 0 < d j := add_pos_of_nonneg_of_pos (abs_nonneg _) (inv_pos.mpr q)
  exact replace_layer a (L j) (e j) g fun U z =>
    (h U z).trans ((le_abs_self _).trans (le_add_of_nonneg_right (inv_nonneg.mpr q.le)))

#print axioms charge_small
#print axioms regular_le
#print axioms replace_layer
#print axioms replacement

end YMCS.Torus.WilsonLoop.Time
