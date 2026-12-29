import PulseNear
/-!
# The local force has a Gaussian characteristic function to order inverse beta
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

open Vacuum.Forest
variable (x : Base N) {c D : ℝ}

def errorRate (c : ℝ) (k : ℕ) := 4 * Real.exp c + 8*(k:ℝ)^2 + 1/4

theorem comparison (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (r : ℝ) :
    ‖signal e x β k r - target r‖ ≤ errorRate c k * r^2 / β := by
  have y : 0 < β := by linarith
  rcases le_or_gt (4*(k:ℝ)^2*r^2) β with h|h
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (profile β r) _).trans
      ((add_le_add (near e x d p b w r h) (gaussian_error y r)).trans ?_)
    rw [← add_div,← add_mul]
    apply div_le_div_of_nonneg_right _ y.le
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold errorRate
    linarith only [sq_nonneg (k:ℝ)]
  · refine (norm_sub_le _ _).trans ((add_le_add (contraction e x d β k r)
      (target_le r)).trans ?_)
    rw [le_div_iff₀ y,errorRate]
    linarith only [h,mul_nonneg (Real.exp_pos c).le (sq_nonneg r),sq_nonneg r]

theorem gaussian (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {N : Shape} {n : ℕ} (e : (N 2).val = n+1) (x : Base N) {β : ℝ},
      EvenBox N → 4 ≤ β → Real.log β ≤ LocalDet.BulkFree.volume N → ∀ r : ℝ,
      ‖signal e x β k r - (Real.exp (-(2*r^2)) : ℂ)‖ ≤ C * r^2 / β := by
  obtain ⟨D,p⟩ := prices (c:=1) zero_lt_one
  refine ⟨errorRate (Mirror.fee k D) k,by unfold errorRate;positivity,?_⟩
  intro N n e x β d b v r
  exact comparison e x d p b (Mirror.fund p k v) r

#print axioms comparison
#print axioms gaussian

end Pulse
end YMCS.Torus.WilsonLoop.Time
