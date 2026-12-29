import SlabPadFace

/-!
# The scalar condition implies the rectangle test
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}
variable {x : Site N} {z : ℂ}
open XJ.Match.Cross.Gram
variable {X : Site (rect a b r r)} {Y : Site (rect a b t t)}
open BoxControl Shell.Unpaired
open Chart (dim)
variable {c d : ℕ} {w : Mesh 1} {f e : Axis}
open Five.Exterior.LimitRank (Accuracy Fast pref CloseAt)
open Real
variable {P : Period → ℝ} {μ ρ : ℝ}
open Five.Exterior
open ThermalBound (Scalar)
variable {V : Fin n → Vertex}

lemma polynomial_cost {δ : ℝ} (v : 0 < δ) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^m ≤ exp (δ*n) := by
  have t : Tendsto (fun n : ℕ => δ*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop v
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp t
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : 0 < δ^m))] with n y
  change (δ*(n:ℝ))^m * exp (-(δ*n)) < δ^m at y
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),mul_pow] at y
  exact ((mul_lt_mul_iff_right₀ (by positivity : 0 < δ^m)).mp y).le

theorem slow (s : Scalar l r) (W : Axis → Samples 4 → ℂ)
    (h : ∀ i, FourLimit l i (W i)) : Slow W := by
  obtain ⟨C,m,p,b⟩ := polynomial s
  intro δ v
  refine ⟨C^4,by positivity,?_⟩
  filter_upwards [b,polynomial_cost v (m*4),eventually_ge_atTop 2] with n y q u
  intro a b c A B D i e t
  refine (face_le (h i) (u.trans A.1) (u.trans B.1) (u.trans D.1) t
    (y a b c A B D)).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left q (by positivity)

theorem tested (s : Scalar l r) : Tested l := by
  have h (i : Axis) : ∃ W, FourLimit l i W :=
    (settles_iff _).mp (products l 4 (by decide) (fun _ => diag i))
  choose W u using h
  exact ⟨W,u,slow s W u⟩

theorem rectangle_test (s : Scalar l r) : RectangleTest l := by
  obtain ⟨W,h,u⟩ := tested s
  exact physical_test h u

#print axioms polynomial_cost
#print axioms slow
#print axioms tested
#print axioms rectangle_test

end YMCS.Marked.Padding
