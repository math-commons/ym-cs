import DualLabels

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)

open Metric
def distanceCost (a : Letter l M J) :=
  1/(l.val:ℝ) * diam (region q a.val.1 a.val.2)

def footprint (a : Letter l M J) : Finset (Scaled l M) :=
  (Set.toFinite (region q a.val.1 a.val.2)).toFinset.image (resize (1/(l.val:ℝ)))

lemma keeps_high (a : Letter l M J) (x : Free l M) (h : x ∈ supportAt (high a.val.2)) :
    anchor l M x ∈ footprint q a :=
  mem_image.mpr ⟨locate x.val.1,(Set.Finite.mem_toFinset _).mpr (high_present q _ _ h),rfl⟩

lemma keeps_low (a : Letter l M J) (j : J) (h : j ∈ (low a.val.2).support) :
    whereAt q j ∈ footprint q a :=
  mem_image.mpr ⟨q j,(Set.Finite.mem_toFinset _).mpr (low_present q _ _ h),rfl⟩

lemma nonneg (a : Letter l M J) : 0 ≤ distanceCost q a :=
  mul_nonneg (by positivity) diam_nonneg

lemma fits (a : Letter l M J) :
    ∀ x ∈ footprint q a, ∀ y ∈ footprint q a, dist x y ≤ distanceCost q a := by
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  rw [Ward.Path.scaled (by positivity)]
  exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem (Set.toFinite _).isBounded
    ((Set.Finite.mem_toFinset _).mp hv) ((Set.Finite.mem_toFinset _).mp hw)) (by positivity)

def pay (a : Letter l M J) := Real.exp (rateOut s * distanceCost q a)
def rebate (a : Letter l M J) := (pay s q a : ℂ)⁻¹

lemma allowance (a : Letter l M J) :
    ‖rebate s q a‖ * Real.exp (rateOut s * distanceCost q a) ≤ 1 := by
  rw [rebate,pay,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),inv_mul_cancel₀ (Real.exp_pos _).ne']

lemma split_pay (a : Letter l M J) (x : Free l M) (h : x ∈ supportAt (high a.val.2)) :
    pay s q a ≤ falloff s x a.val.1 * (toll s q a.val.1).val a.val.2 := by
  let R := region q a.val.1 a.val.2
  have d : dist (locate x.val.1) (locate (home l M a.val.1)) ≤ diam R :=
    dist_le_diam_of_mem (Set.toFinite _).isBounded (high_present q _ _ h) (Or.inl rfl)
  have y : rateOut s * distanceCost q a = s.r/2 * diam R := by
    change s.r/2*l.val*(1/l.val*diam R) = _
    field_simp
  change Real.exp _ ≤ Real.exp _ * Real.exp (s.r * diam R)
  rw [← Real.exp_add,Real.exp_le_exp,y]
  linarith [mul_le_mul_of_nonneg_left d (half_pos s.disk.data.pos).le]

end
end YMCS.Torus.Vacuum.Slice.TwoFields
