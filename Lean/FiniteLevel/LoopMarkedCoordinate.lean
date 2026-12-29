import LoopMarkedRotations

/-!
# Exact one-site color covariance of the physical conditioned triple
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)

include hr

theorem integrable_triple {D : Type} [NormedAddCommGroup D] {f : T → D} (h : Continuous f) :
    Integrable f (cube r) := by
  letI : IsProbabilityMeasure (cube r) := YMCS.Conditioned.prob (volume : Measure T) hr
  have t := YMCS.Gibbs.single (volume : Measure T) r
  have z := h.continuousOn.integrableOn_compact (μ:=cube r) t.compact
  unfold IntegrableOn at z
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂cube r, _ from t.full)] at z
  exact z

theorem coordinate_square (i : Axis) : (∫ x : T, (x i)^2 ∂cube r) = factor r := by
  have e := total_variance (volume : Measure T) Slice.triple_dim hr
  change (∫ x : T, ‖x‖^2 ∂cube r) = 3 * factor r at e
  have q (x : T) : ‖x‖^2 = ∑ j, (x j)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  simp only [q] at e
  rw [integral_finsetSum _ (f:=fun j (x:T) => (x j)^2)
    (fun j _ => integrable_triple hr (by fun_prop))] at e
  have d := sum_congr (s₁:=univ) rfl (fun j _ => exchange r j i)
  rw [d,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at e
  linarith

theorem coordinate (i j : Axis) :
    (∫ x : T, x i*x j ∂cube r) = if i=j then factor r else 0 := by
  by_cases h : i=j
  · simpa [h,pow_two] using coordinate_square hr j
  rw [if_neg h,orthogonal _ _ _ h]

theorem factor_bounds : 0 ≤ factor r ∧ factor r < 1 ∧
    1 - factor r ≤ 8 * Real.exp (-3*r^2/8) ∧ |1 - factor r| ≤ 64 / (3*r^2) :=
  ⟨nonnegative _ Slice.triple_dim hr,below_one _ hr,loss _ Slice.triple_dim hr,
    loss_price _ Slice.triple_dim hr⟩

#print axioms integrable_triple
#print axioms coordinate_square
#print axioms coordinate
#print axioms factor_bounds
end YMCS.Torus.WilsonLoop.Marked.Ball
