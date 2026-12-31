import ParityMatrixThird
/-!
# A third-cumulant estimate with no dimension factor
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
namespace Signs
variable {ι : Type} [Fintype ι]
open YMCS.Triple Torus Torus.Vacuum Torus.Vacuum.Slice
local notation "Noise" => PiLp 2 (fun _ : ι => Colour.Triple)
variable {f : (PiLp 2 (fun _ : ι => Colour.Triple)) → ℝ} {B R : ℝ}
variable {g : (PiLp 2 (fun _ : ι => Colour.Triple)) → ℝ}

theorem double_cost (q : QuadPoly f) (p : QuadPoly g)
    (a : UnitCost f B) (b : UnitCost g B) (w : 0 < B) (r : 0 < R)
    (x y : Noise) (u : ‖x.ofLp‖ ≤ R) (v : ‖y.ofLp‖ ≤ 1) :
    |crossTerm f (vector p y) x| ≤ 16 * B^2 * R := by
  have s := vector_norm p (by positivity) (b.rows p w.le) y v
  have t : ‖(R⁻¹ • x).ofLp‖ ≤ 1 := by
    change ‖R⁻¹ • x.ofLp‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r)]
    exact (inv_mul_le_iff₀ r).mpr (by simpa using u)
  have e := a.test q w.le (by positivity) _ _ s t
  have k : crossTerm f (vector p y) (R⁻¹ • x) = R⁻¹ * crossTerm f (vector p y) x :=
    map_smul (crossLinear q.1 q.2 (vector p y)) R⁻¹ x
  rw [k,abs_mul,abs_of_pos (inv_pos.mpr r)] at e
  exact ((inv_mul_le_iff₀ r).mp e).trans_eq (by ring)

theorem general_third {H : Noise → ℝ} (d : QuadPoly H) (z : H 0 = 0)
    (r : 0 < R) (h : Rows H R) (q : QuadPoly f) (p : QuadPoly g)
    (a : UnitCost f B) (b : UnitCost g B) (w : 0 < B) :
    |third (stdGaussian Noise) H f g| ≤ 48 * B^2 * R := by
  refine (average_test _ _ (third_sum d z q p) (C:=16*B^2*R + 16*B^2*R) ?_).trans_eq (by ring)
  intro i
  have e := probe_size i
  have u := vector_norm d r.le h _ e
  exact (abs_add_le _ _).trans (add_le_add
    (double_cost q p a b w r _ _ u e) (double_cost p q b a w r _ _ u e))

#print axioms double_cost
#print axioms general_third
end Signs
end YMCS.Curvature.Block.Matching
end
